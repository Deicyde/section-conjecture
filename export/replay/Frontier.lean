module

public import Lean.Replay
public import LeanExport.Parse
import all Lean.Environment
import all LeanExport.Parse
import Lean.Util.FoldConsts

/-!
# Batch checking with a bounded kernel environment

Only `Kernel.Environment.replay` adds declarations, including the original proof
bodies. The private environment constructor is used exclusively to erase entries.
The returned state is an internal cache for checking the next batch. It is not
a serializable Lean module and must never be imported as a proof.

The input is a second export. Non-target imported proofs are declared
as safe opaque constants with unchanged types, universe parameters and
values. The kernel checks those values in full. They cannot be unfolded
under subsequent reduction. All theorem values still declared as theorems
are retained with their complete dependencies, as are all definitions.
-/

open Lean
namespace Frontier

public structure State where
  private mk ::
  env : Kernel.Environment
  checked : Nat
  erased : Nat
  /-- All names ever checked. True means the caller has requested collection. -/
  private requested : Std.HashMap Name Bool
  /-- Incoming edges from currently live signatures and computational bodies. -/
  private users : Std.HashMap Name Nat
  private allowed : Std.HashMap Name ConstantInfo

private def standard : List Name := [`propext, `Classical.choice, `Quot.sound]
private def foundational : List Name :=
  [`Iff, `Iff.intro, `Nonempty, `Nonempty.intro, `Eq, `Eq.refl, `Quot, `Quot.mk]
private def quotients : List Name := [`Quot, `Quot.mk, `Quot.lift, `Quot.ind]

/-- Read the three allowed axiom signatures and their logical primitives from Lean.
These modules contribute no declarations to the replay environment. -/
public def init : IO State := do
  let mut allowed := {}
  let lib := (← findSysroot) / "lib" / "lean" / "Init"
  for file in ["Prelude.olean", "Core.olean"] do
    let (data, _) ← readModuleData (lib / file)
    for ci in data.constants do
      if (ci.isAxiom && standard.contains ci.name) || foundational.contains ci.name then
        allowed := Std.HashMap.insert allowed ci.name ci
  unless allowed.size == standard.length + foundational.length do
    throw <| IO.userError "cannot find the three trusted Lean axiom signatures"
  return ⟨(← mkEmptyEnvironment).toKernelEnv, 0, 0, {}, {}, allowed⟩

/-- Keep primitives even when their names are implicit in literals or reductions. -/
private def collectible (ci : ConstantInfo) : Bool :=
  (ci.isDefinition || ci.isTheorem || (ci matches .opaqueInfo _)) &&
    ![`Nat, `Bool, `String, `Char, `List, `Array, `ByteArray, `UInt8, `UInt16, `UInt32,
      `UInt64, `USize, `Int, `Fin, `BitVec, `Eq, `HEq, `Quot].contains ci.name.getRoot

/-- Multiplicities between expressions are harmless. Use identical counts on
insertion and removal. `Expr.getUsedConstants` includes projection type names. -/
private def deps (ci : ConstantInfo) : Array Name := Id.run do
  let mut names := ci.type.getUsedConstants
  match ci with
  | .defnInfo d => names := names ++ d.value.getUsedConstants
  | .thmInfo th => names := names ++ th.value.getUsedConstants
  | .inductInfo i => names := names ++ i.all.toArray ++ i.ctors.toArray
  | .ctorInfo c => names := names.push c.induct
  | .recInfo r =>
    names := names ++ r.all.toArray
    for rule in r.rules do
      names := (names.push rule.ctor) ++ rule.rhs.getUsedConstants
  | _ => pure ()
  return names

private def eraseOnly (env : Kernel.Environment) (n : Name) : Kernel.Environment :=
  { env with constants.map₁ := env.constants.map₁.erase n,
             constants.map₂ := env.constants.map₂.erase n }

private def collect (s : State) (drop : Array Name) : IO State := do
  let ⟨env, checked, erased, requested, users, allowed⟩ := s
  let mut env := env
  let mut requested := requested
  let mut users := users
  let mut erased := erased
  let mut todo := #[]
  for n in drop do
    unless requested[n]? == some false do
      throw <| IO.userError s!"unknown or repeated drop request for {n}"
    requested := requested.insert n true
    if !users.contains n then todo := todo.push n
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    let some ci := env.find? n | throw <| IO.userError s!"missing entry at collection for {n}"
    unless collectible ci do continue
    if users.contains n then throw <| IO.userError s!"live entry queued for collection: {n}"
    env := eraseOnly env n
    if (env.find? n).isSome then throw <| IO.userError s!"collection failed for {n}"
    erased := erased + 1
    for dep in deps ci do
      let some count := users[dep]? | throw <| IO.userError s!"reference count lost at {dep}"
      if count == 1 then
        users := users.erase dep
        if requested[dep]? == some true then todo := todo.push dep
      else
        users := users.insert dep (count - 1)
  return ⟨env, checked, erased, requested, users, allowed⟩

private def checkBlock (cs : Std.HashMap Name ConstantInfo) (ci : ConstantInfo) : IO Unit := do
  if let .inductInfo ind := ci then
    unless ind.all.contains ci.name do throw <| IO.userError s!"incomplete family at {ci.name}"
    for n in ind.all do
      let some (.inductInfo member) := cs[n]? |
        throw <| IO.userError s!"missing family member {n}"
      unless member.all == ind.all do throw <| IO.userError s!"inconsistent family at {n}"
      for c in member.ctors do
        let some (.ctorInfo ctor) := cs[c]? | throw <| IO.userError s!"missing constructor {c}"
        unless ctor.induct == n do throw <| IO.userError s!"wrong parent of constructor {c}"

/-- Compute an export variant with selected proof constants opaque.
Only the declaration tag changes. Types and values remain literal. -/
public def adapt (ci : ConstantInfo) (keep : Bool) : ConstantInfo := Id.run do
  let .thmInfo v := ci | return ci
  if keep || [`GlnComparison, `CheckedBoundary, `Sample, `WellFounded, `Acc,
      `Nat, `Int, `Prod, `Rat, `List, `Fin, `Array, `BitVec].contains v.name.getRoot then
    return ci
  if let .str _ key := v.name then
    if key.startsWith "_proof_" || key.startsWith "proof_" || key.startsWith "_auxLemma" then
      return ci
  if v.type.getUsedConstants.any (fun n => n == `WellFounded || n == `Acc) then return ci
  return .opaqueInfo {toConstantVal := v.toConstantVal, value := v.value, all := v.all, isUnsafe := false}

/-- Check one batch from LeanExport. The quotient package can straddle batches.
Any new request is applied only after all declarations in the batch have passed. -/
public def stepEnv (s : State) (chunk : LeanExport.ExportedEnv) (drop : Array Name) :
    IO State := do
  let ⟨env, checked, erased, requested, users, allowed⟩ := s
  let ⟨cs, order⟩ := chunk
  unless order.size == cs.size do throw <| IO.userError "misaligned declaration table"
  let mut requested := requested
  for n in order do
    let some ci := cs[n]? | throw <| IO.userError s!"declaration missing from batch: {n}"
    unless ci.name == n do throw <| IO.userError s!"inconsistent declaration key: {n}"
    let (dup, next) := requested.containsThenInsert n false
    if dup then throw <| IO.userError s!"repeated declaration: {n}"
    requested := next
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"non-safe declaration: {n}"
    if (ci.isAxiom || allowed.contains n) && allowed[n]? != some ci then
      throw <| IO.userError s!"unexpected axiom or altered foundational declaration: {n}"
    unless (ci matches .quotInfo _) == quotients.contains n do
      throw <| IO.userError s!"inconsistent quotient record: {n}"
    unless n != `Quot && quotients.contains n do
      if (env.find? n).isSome then throw <| IO.userError s!"declaration already in kernel: {n}"
    checkBlock cs ci

  -- This is the same quotient rule as stock LeanChecker. Quot generates its
  -- three auxiliary constants during replay. Compare all four when read.
  let mut replay := cs
  for n in quotients.tail do
    if replay.contains n then replay := replay.erase n
  let env ← env.replay replay
  let mut users := users
  for n in order do
    let some ci := env.find? n | throw <| IO.userError s!"kernel omitted {n}"
    unless cs[n]? == some ci do throw <| IO.userError s!"kernel record mismatch: {n}"
    if let .opaqueInfo th := ci then
      for dep in th.value.getUsedConstants do
        unless (env.find? dep).isSome do
          throw <| IO.userError s!"missing proof dependency {dep} at {n}"
    for dep in deps ci do
      unless (env.find? dep).isSome do
        throw <| IO.userError s!"missing declaration dependency {dep} at {n}"
      users := users.alter dep fun k => some (k.getD 0 + 1)
  collect ⟨env, checked + cs.size, erased, requested, users, allowed⟩ drop

/-- Driver convenience function. The parser's internal State requires
`import all LeanExport.Parse` and this wrapper requires `import all Frontier`. -/
def step (s : State) (chunk : LeanExport.Parse.State) (drop : Array Name) : IO State :=
  stepEnv s ⟨chunk.constMap, chunk.constOrder⟩ drop

/-- Reject incomplete packages, unreported generated declarations, missing
targets, or dangling computational dependencies before accepting a stream. -/
public def finish (s : State) (targets : Array Name) : IO Unit := do
  if s.env.quotInit then
    for n in quotients do
      unless s.requested.contains n do throw <| IO.userError s!"missing quotient record: {n}"
  let mut live := 0
  for (n, ci) in s.env.constants do
    unless s.requested.contains n do throw <| IO.userError s!"unreported kernel entry: {n}"
    for dep in deps ci do
      unless (s.env.find? dep).isSome do
        throw <| IO.userError s!"unresolved final dependency {dep} of {n}"
    live := live + 1
  unless s.checked == s.requested.size && s.checked == s.erased + live do
    throw <| IO.userError "final declaration count mismatch"
  for n in targets do
    let some (.thmInfo _) := s.env.find? n | throw <| IO.userError s!"missing final theorem: {n}"

end Frontier
