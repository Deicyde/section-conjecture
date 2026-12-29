module
import all Frontier
import all LeanExport.Parse
import Lean

open Lean

private def testPrefix (s : Frontier.State) (f : IO.FS.Stream) (limit : Nat) : IO Frontier.State := do
  let _ ← f.getLine
  let mut p : LeanExport.Parse.State := { stream := f }
  let mut state := s
  for i in [2:limit+1] do
    let line ← f.getLine
    if line.isEmpty then throw <| IO.userError s!"truncated at {i}"
    let (_, next) ← StateT.run (LeanExport.Parse.parseItem line) p
    p := next
    if p.constOrder.size >= 64 || (line.startsWith "{\"quot\":") || i == limit then
      state ← Frontier.step state p #[]
      p := { p with constMap := {}, constOrder := #[] }
  Frontier.finish state #[]
  IO.println s!"Checked {state.checked} declarations from {limit} rows"
  return state

private def batch (cs : Array ConstantInfo) : LeanExport.ExportedEnv :=
  ⟨cs.foldl (fun a ci => a.insert ci.name ci) {}, cs.map (·.name)⟩

private def th (n v : Name) : ConstantInfo := .thmInfo
  { name := n, type := mkConst `True, value := mkConst v, levelParams := [], all := [n] }

private def defn (n v : Name) : ConstantInfo := .defnInfo
  { name := n, type := mkConst `True, value := mkConst v, levelParams := [], all := [n],
    hints := .abbrev, safety := .safe }

private def reject (desc : String) (act : IO Frontier.State) : IO Unit := do
  try
    discard act
  catch _ =>
    IO.println s!"Rejected {desc}"
    return
  throw <| IO.userError s!"accepted {desc}"

public def main (args : List String) : IO Unit := do
  let s ← Frontier.init
  let path :: limit :: _ := args | throw <| IO.userError "expected file and row limit"
  let f ← IO.FS.Handle.mk path .read
  let s ← testPrefix s (.ofHandle f) limit.toNat!
  let proofA := th `Sample.first `True.intro
  let proofB : ConstantInfo := .opaqueInfo
    { name := `Sample.second, type := mkConst `True, value := mkConst `Sample.first,
      levelParams := [], all := [`Sample.second], isUnsafe := false }
  let defA := defn `Sample.third `Sample.second
  let s ← Frontier.stepEnv s (batch #[proofA, proofB, defA]) #[`Sample.first, `Sample.second]
  unless s.erased == 1 && (s.env.find? `Sample.second).isSome do
    throw <| IO.userError "did not defer drop needed by definition"
  let last : ConstantInfo := .opaqueInfo
    { name := `Sample.fourth, type := mkConst `True, value := mkConst `Sample.third,
      levelParams := [], all := [`Sample.fourth], isUnsafe := false }
  let s ← Frontier.stepEnv s (batch #[last, th `Sample.last `Sample.fourth]) #[`Sample.third]
  unless s.erased == 3 do throw <| IO.userError "failed cascading drop"
  Frontier.finish s #[`Sample.last]
  IO.println s!"Collected {s.erased} declarations and kept the target"
  reject "name reuse" (Frontier.stepEnv s (batch #[proofA]) #[])
  reject "a reference to an erased proof" (Frontier.stepEnv s (batch #[th `Sample.bad `Sample.first]) #[])
  reject "an ill-typed theorem" (Frontier.stepEnv s (batch #[th `Sample.bad `Nat.zero]) #[])
  reject "unknown drop" (Frontier.stepEnv s (batch #[]) #[`Sample.absent])
  reject "repeated drop" (Frontier.stepEnv s (batch #[]) #[`Sample.first])
