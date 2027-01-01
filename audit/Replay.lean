import Lean
import Lean.Replay

/-! Audit executable. No proof file imports this module. -/
open Lean

def closure (env : Environment) (roots : Array Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut q := roots
  let mut cs : Std.HashMap Name ConstantInfo := {}
  while !q.isEmpty do
    let n := q.back!
    q := q.pop
    if cs.contains n then continue
    let some ci := env.find? n | throw <| IO.userError s!"missing declaration {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe dependency {n}"
    if let .axiomInfo _ := ci then
      if ![`propext, `Classical.choice, `Quot.sound].contains n then
        throw <| IO.userError s!"unexpected axiom {n}"
      IO.println s!"axiom {n}"
    cs := cs.insert n ci
    for m in ci.getUsedConstantsAsSet do
      if !cs.contains m then q := q.push m
    if let .inductInfo v := ci then
      for m in v.all do
        if !cs.contains m then q := q.push m
    if let .quotInfo _ := ci then
      for m in [`Eq, `Quot, `Quot.ind, `Quot.lift, `Quot.mk] do
        if !cs.contains m then q := q.push m
  return cs

def main (args : List String) : IO Unit := do
  let [rootFile,graphFile] := args | throw <| IO.userError "expected roots-file and graph-file"
  initSearchPath (← findSysroot)
  let names := ((← IO.FS.readFile rootFile).splitOn "\n").toArray.map (·.trimAscii.toString)
  let roots := (names.filter (· != "")).map String.toName
  if roots.isEmpty then throw <| IO.userError "empty audit"
  let env ← importModules #[{module := `Common}] {} 0
  IO.println "Full audit"
  let cs ← closure env roots
  IO.println s!"roots {roots.size}, transitive closure {cs.size}"
  (← IO.getStdout).flush
  IO.FS.withFile graphFile .write fun out => do
    for (n, ci) in cs do
      if !Name.isPrefixOf `Common n && !Name.isPrefixOf `_private.Common n &&
         !Name.isPrefixOf `Nonlinear n && !Name.isPrefixOf `_private.Nonlinear n &&
         !Name.isPrefixOf `Repeated n && !Name.isPrefixOf `_private.Repeated n &&
         !Name.isPrefixOf `Transition n && !Name.isPrefixOf `_private.Transition n &&
         !Name.isPrefixOf `Bianchi51 n && !Name.isPrefixOf `_private.Bianchi51 n &&
         !Name.isPrefixOf `BianchiZero n && !Name.isPrefixOf `BianchiPast n &&
         !Name.isPrefixOf `BianchiAttractor n && !Name.isPrefixOf `Bianchi32 n &&
         !Name.isPrefixOf `_private.BianchiZero n && !Name.isPrefixOf `_private.BianchiPast n &&
         !Name.isPrefixOf `_private.BianchiAttractor n && !Name.isPrefixOf `_private.Bianchi32 n then continue
      for d in ci.getUsedConstantsAsSet do
        out.putStrLn s!"{n}\t{d}"
  -- The kernel generates these declarations itself from Quot.
  let input := [`Quot.mk, `Quot.ind, `Quot.lift].foldl (fun map n => map.erase n) cs
  let empty := (← mkEmptyEnvironment 0).toKernelEnv
  let verified ← empty.replay input
  for (n, ci) in cs do
    let some checked := verified.find? n | throw <| IO.userError s!"not replayed {n}"
    if checked != ci then throw <| IO.userError s!"declaration changed at {n}"
  IO.println s!"PASS: empty kernel accepted and matched {cs.size} declarations"
