import Lean
import LeanExport.Basic

/-!
Export every safe constant from the project and its transitive proof
dependencies. Select by module, since some declarations extend existing
namespaces. This program is separate from the mathematical library.
-/

open Lean

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Schinzel}] {}
  let base : Array Name := #[`Quot, `Quot.mk, `Quot.lift, `Quot.ind,
    `propext, `Classical.choice, `Quot.sound]
  let mut targets := base
  let mut seen := 0
  let mut counts := 0
  for modName in env.header.moduleNames, decls in env.header.moduleData do
    if (`Schinzel).isPrefixOf modName then
      counts := counts + 1
      for name in decls.constNames do
        let some ci := env.find? name | throw <| IO.userError s!"Missing {name}"
        seen := seen + 1
        if ci.isUnsafe || ci.isPartial then
          IO.eprintln s!"Runtime declaration: {name}"
        else
          targets := targets.push name
  if targets.size == base.size then throw <| IO.userError "No project declarations found"
  IO.eprintln s!"Exporting {targets.size - base.size} safe declarations from {seen} names in {counts} modules."
  LeanExport.dumpEnv env (some targets.toList)
