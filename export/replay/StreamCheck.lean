module
import all Frontier
import all LeanExport.Parse
import Lean

/-!
# Replay every declaration in a sequential Lean export

The plan supplies row counts and suggestions for deletion only. It
cannot supply a declaration. No declaration is loaded from an olean
or admitted in place of its proof. Stream the authenticated NDJSON.
-/
open Lean

namespace StreamCheck

private def exactBytes (f : IO.FS.Handle) (n : Nat) : IO ByteArray := do
  let mut data ← f.read n.toUSize
  while data.size < n do
    let more ← f.read (n - data.size).toUSize
    if more.size == 0 then throw <| IO.userError "truncated plan"
    data := data ++ more
  return data

@[inline] private def natAt (a : ByteArray) (i : Nat) : Nat :=
  a[i]!.toNat + (a[i+1]!.toNat + (a[i+2]!.toNat + a[i+3]!.toNat * 256) * 256) * 256

private def word (f : IO.FS.Handle) : IO Nat := do
  return natAt (← exactBytes f 4) 0

private def numbers (f : IO.FS.Handle) : IO (Array Nat) := do
  let n ← word f
  if n == 0 then return #[]
  let bytes ← exactBytes f (4*n)
  let mut arr := Array.emptyWithCapacity n
  for i in [:n] do
    arr := arr.push (natAt bytes (4*i))
  return arr

/-- The interval is contiguous and fresh. In particular a plan cannot
rebind an old index that was evicted from the parser in an earlier batch. -/
private def trim (map : Std.HashMap Nat α) (old lo hi : Nat)
    (save remove : Array Nat) : IO (Std.HashMap Nat α) := do
  unless hi ≥ lo && map.size == old + (hi-lo) do
    throw <| IO.userError s!"invalid table length {map.size} over [{lo},{hi}) from {old}"
  let mut map := map
  let mut j := 0
  for i in [lo:hi] do
    if save[j]? == some i then
      unless map.contains i do throw <| IO.userError s!"index absent at {i}"
      j := j+1
    else
      map := map.erase i
  unless j == save.size && map.size == old + save.size do
    throw <| IO.userError s!"nonconsecutive or repeated id in [{lo},{hi})"
  for i in remove do
    unless i < lo && map.contains i do throw <| IO.userError s!"invalid release at {i}"
    map := map.erase i
  return map

private def readChunk (p : LeanExport.Parse.State) (rows : Nat) : IO LeanExport.Parse.State := do
  let stream := p.stream
  let mut p := p
  for _ in [:rows] do
    let line ← stream.getLine
    if line.isEmpty then throw <| IO.userError "truncated export"
    let (_, next) ← StateT.run (LeanExport.Parse.parseItem line) p
    p := next
  return p

private def advance (f mask : IO.FS.Handle) (state : Frontier.State)
    (p : LeanExport.Parse.State) (loE loN : Nat) (first : Bool) :
    IO (Frontier.State × LeanExport.Parse.State × Nat × Nat × Nat) := do
  let n ← word f
  let a ← word f
  let b ← word f
  let c ← word f
  let d ← word f
  unless a == loE && c == loN && n > 0 do throw <| IO.userError "invalid plan ranges"
  let eKeep ← numbers f
  let eDelete ← numbers f
  let nKeep ← numbers f
  let nDelete ← numbers f
  let requests ← numbers f
  let prevE := p.exprMap.size
  let prevN := p.nameMap.size
  let p ← readChunk p (if first then n-1 else n)
  let mut ds := #[]
  for i in requests do
    let some name := p.nameMap[i]? | throw <| IO.userError s!"missing name {i}"
    ds := ds.push name
  let ⟨stream, nm, lm, em, rm, cs, order⟩ := p
  let em ← trim em prevE a b eKeep eDelete
  let nm ← trim nm prevN c d nKeep nDelete
  let converted := cs.map fun _ v => Frontier.adapt v (state.checked < 40000)
  let mut flags := ByteArray.empty
  for name in order do
    let some (.thmInfo th) := cs[name]? | continue
    match converted[name]? with
    | some (.opaqueInfo o) =>
      unless th.value == o.value && th.toConstantVal == o.toConstantVal &&
          th.all == o.all && !o.isUnsafe do throw <| IO.userError s!"changed proof {name}"
      flags := flags.push 1
    | some (.thmInfo _) => flags := flags.push 0
    | _ => throw <| IO.userError "invalid tag"
  let s ← Frontier.stepEnv state ⟨converted, order⟩ ds
  mask.write flags
  mask.flush
  return (s, ⟨stream, nm, lm, em, rm, {}, #[]⟩, b, d, n)

def run (plan : String) (source : IO.FS.Stream) (targets : Array Name) : IO Unit := do
  let f ← IO.FS.Handle.mk plan .read
  let mask ← IO.FS.Handle.mk (plan ++ ".tags") .write
  let batches ← word f
  let count ← word f
  let mut s ← Frontier.init
  let headerLine ← source.getLine
  unless headerLine.startsWith "{\"meta\":" do throw <| IO.userError "missing metadata"
  let mut p : LeanExport.Parse.State := { stream := source }
  let mut loE := 0
  let mut loN := 1
  let mut rows := 0
  let t ← IO.monoMsNow
  for i in [:batches] do
    let (s', p', b, d, n) ← advance f mask s p loE loN (i == 0)
    s := s'
    p := p'
    loE := b
    loN := d
    rows := rows+n
    IO.println s!"batch {i+1}/{batches} time {(← IO.monoMsNow)-t}ms rows {rows} expr {b} checked {s.checked} live {s.checked-s.erased} parser {p.exprMap.size} names {p.nameMap.size}"
    (← IO.getStdout).flush
  unless (← source.getLine).isEmpty && (← f.read 1).size == 0 do
    throw <| IO.userError "trailing data"
  unless batches > 0 && count == s.checked do throw <| IO.userError "declaration count mismatch"
  Frontier.finish s targets
  IO.println s!"Replay succeeded for {s.checked} declarations, {rows} rows, {loE} expressions."
  for target in targets do IO.println s!"Checked {target}"

end StreamCheck

public def main (args : List String) : IO Unit := do
  let plan :: path :: targets := args | throw <| IO.userError "expected plan file theorem..."
  let handle ← IO.FS.Handle.mk path .read
  StreamCheck.run plan (.ofHandle handle) (targets.toArray.map String.toName)
