import Lean
import LeanExport.Basic

/-!
Export every safe constant from the project and its transitive proof
dependencies. Select by module, since some declarations extend existing
namespaces. This program is separate from the mathematical library.
-/

open Lean

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  unless args.isEmpty || args == ["--linked"] do
    throw <| IO.userError "Usage: export [--linked]"
  let linked := args == ["--linked"]
  let mods : Array Import := #[{module := `Schinzel}]
  let mods := if linked then mods.push {module := `LinkedWitt} else mods
  let env ← importModules mods {}
  let base : Array Name := #[`Quot, `Quot.mk, `Quot.lift, `Quot.ind,
    `propext, `Classical.choice, `Quot.sound]
  let mut targets := base
  let mut seen := 0
  let mut counts := 0
  let mut checkedLink := false
  for modName in env.header.moduleNames, decls in env.header.moduleData do
    if (`Schinzel).isPrefixOf modName || (linked && modName == `LinkedWitt) then
      counts := counts + 1
      if modName == `LinkedWitt then checkedLink := true
      for name in decls.constNames do
        let some ci := env.find? name | throw <| IO.userError s!"Missing {name}"
        seen := seen + 1
        if ci.isUnsafe || ci.isPartial then
          IO.eprintln s!"Runtime declaration: {name}"
        else
          targets := targets.push name
  if linked && !checkedLink then throw <| IO.userError "LinkedWitt module not found"
  if targets.size == base.size then throw <| IO.userError "No project declarations found"
  IO.eprintln s!"Exporting {targets.size - base.size} safe declarations from {seen} names in {counts} modules."
  LeanExport.dumpEnv env (some targets.toList)
