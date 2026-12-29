import Lean
import Lean.Replay
import Export
import Export.Parse

/-!
# Package the checked solution slice in Lean 4.34.1

Run after replay by the independent stock checker. Read the slice as
data. Import the original local and field statements plus the adapter.
Only reuse constants already available from these modules after checking
their signatures, and the values of definitions, against the export.
Check every new declaration with Lean's kernel before writing a module.
-/

set_option autoImplicit false
open Lean

namespace ApplicationModule

abbrev Decls := Std.HashMap Name ConstantInfo

private def checkShared (v w : ConstantInfo) : M Unit := do
  unless v.name == w.name && v.levelParams == w.levelParams &&
      (← removeMData v.type) == w.type do
    throw <| IO.userError s!"shared signature changed at {w.name}"
  match v, w with
  | .defnInfo a, .defnInfo b =>
    unless (← removeMData a.value) == b.value && a.safety == b.safety do
      throw <| IO.userError s!"shared definition changed at {w.name}"
  | .inductInfo a, .inductInfo b =>
    unless a.all == b.all && a.ctors == b.ctors && a.numParams == b.numParams &&
        a.numIndices == b.numIndices && a.isRec == b.isRec && a.isReflexive == b.isReflexive do
      throw <| IO.userError s!"shared inductive changed at {w.name}"
  | .ctorInfo a, .ctorInfo b =>
    unless a.induct == b.induct && a.numParams == b.numParams &&
        a.numFields == b.numFields && a.cidx == b.cidx do
      throw <| IO.userError s!"shared constructor changed at {w.name}"
  | .recInfo a, .recInfo b =>
    unless a.all == b.all && a.numParams == b.numParams && a.numIndices == b.numIndices &&
        a.numMotives == b.numMotives && a.numMinors == b.numMinors && a.k == b.k &&
        a.rules.length == b.rules.length do
      throw <| IO.userError s!"shared recursor changed at {w.name}"
    for x in a.rules, y in b.rules do
      unless x.ctor == y.ctor && x.nfields == y.nfields && (← removeMData x.rhs) == y.rhs do
        throw <| IO.userError s!"shared reduction rule changed at {w.name}"
  | .thmInfo .., .thmInfo .. | .opaqueInfo .., .opaqueInfo .. | .quotInfo .., .quotInfo .. =>
    pure ()
  | .axiomInfo .., .axiomInfo .. =>
    unless [`Classical.choice, `propext, `Quot.sound].contains v.name do
      throw <| IO.userError s!"unexpected axiom {v.name}"
  | _, _ => throw <| IO.userError s!"shared declaration kind changed at {w.name}"
  modify fun st => {st with noMDataExprs := {}}

private def partition (env : Environment) (ds : Decls) : IO Decls := M.run env do
  let mut extra : Decls := {}
  for (n, v) in ds do
    if v.isUnsafe || v.isPartial then throw <| IO.userError s!"disallowed declaration {n}"
    match env.toKernelEnv.find? n with
    | some w => checkShared w v
    | none =>
      if v.isAxiom then throw <| IO.userError s!"new axiom {n}"
      extra := extra.insert n v
  return extra

def package (path : String) (smoke : Bool) : IO Unit := do
  let out := if smoke then `BoundaryExample else `GlnApplications
  let file := out.toString ++ ".olean"
  if ← System.FilePath.pathExists file then throw <| IO.userError s!"file exists: {file}"
  let handle ← IO.FS.Handle.mk path .read
  let ds ← Export.parseStream (.ofHandle handle)
  unless ds.constMap.size == ds.constOrder.size do
    throw <| IO.userError "duplicate declaration"
  IO.println s!"Read {ds.constMap.size} exported declarations"
  (← IO.getStdout).flush
  let base := (← importModules #[{module := `GlnTransport}] {}).setMainModule out
  let extra ← partition base ds.constMap
  IO.println s!"Reusing {ds.constMap.size - extra.size} declarations and replaying {extra.size}"
  (← IO.getStdout).flush
  let checked ← base.toKernelEnv.replay extra
  let goals := if smoke then [`CheckedBoundary.GlnComparison.goodReduction] else
    [`GlnComparison.almostAllPlaces, `GlnComparison.goodReduction,
     `GlnComparison.ofOncePunctured, `GlnComparison.ofLocalToGlobal]
  for n in goals do
    let some (.thmInfo th) := extra[n]? | throw <| IO.userError s!"missing new theorem {n}"
    let some (.thmInfo v) := checked.find? n | throw <| IO.userError s!"missing result {n}"
    unless th.type == v.type && th.levelParams == v.levelParams && th.value == v.value do
      throw <| IO.userError s!"replay changed {n}"
    IO.println s!"Replayed {n}"
  writeModule (.ofKernelEnv checked) file (writeIR := false)
  IO.println s!"Wrote {file}"

end ApplicationModule

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  match args with
  | [path] => ApplicationModule.package path false
  | ["--test", path] => ApplicationModule.package path true
  | _ => throw <| IO.userError "expected [--test] file.ndjson"
