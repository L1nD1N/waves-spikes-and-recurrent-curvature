import Lean

open Lean

/-! List public theorem candidates. The driver reconciles them with the
source files and ignores generated lemmas without a source declaration. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Common}] {} 0
  for (n, ci) in env.constants.toList do
    unless #[`Common, `Transition, `Nonlinear, `Repeated].any (fun p => Name.isPrefixOf p n) do continue
    unless ci.isTheorem do continue
    if n.isInternal || n.isImplementationDetail || n.hasMacroScopes then continue
    let some mod := env.getModuleIdxFor? n | throw <| IO.userError s!"no module for {n}"
    let m := env.header.moduleNames[mod.toNat]!
    IO.println s!"{n}\t{m}"
