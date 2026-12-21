import Lean.CoreM
import Lean.Replay

/-!
Run from the project root with `lake env lean --run scripts/Replay.lean`.

Replay all project declarations against the imports external to the
project. Reading each compiled file at its most private available level
includes the local auxiliary lemmas used in theorem bodies. This uses
the same kernel replay API as Lean's leanchecker. It is an additional
consistency check and does not provide an independent kernel.
-/

open Lean

private def moduleData (name : Name) : IO ModuleData := do
  let base ← findOLean name
  let mut files := #[base]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let part := level.adjustFileName base
    if !(← part.pathExists) then break
    files := files.push part
  let parts ← readModuleDataParts files
  let some (data, _) := parts.back? | throw <| IO.userError s!"No data for {name}"
  if h : parts.size = 0 then throw <| IO.userError "Missing import data" else
    return { data with imports := parts[0].1.imports }

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let root := `Schinzel
  let rootData ← moduleData root
  let names := (rootData.imports.map (·.module)).filter (root.isPrefixOf ·)
  if names.isEmpty then throw <| IO.userError "The project root has no imports"
  let mut deps : NameSet := ∅
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut checked := 0
  for name in names.push root do
    let data ← moduleData name
    for imp in data.imports do
      if root.isPrefixOf imp.module then
        unless names.contains imp.module do
          throw <| IO.userError s!"Missing module {imp.module} in root"
      else
        deps := deps.insert imp.module
    for ci in data.constants do
      if let some prev := decls[ci.name]? then
        unless prev == ci do
          throw <| IO.userError s!"Conflicting definitions for {ci.name}"
      else
        decls := decls.insert ci.name ci
        unless ci.isUnsafe || ci.isPartial do checked := checked + 1
  if checked == 0 then throw <| IO.userError "No declarations selected"
  let external := (deps.toList.map fun n => ({module := n} : Import)).toArray
  IO.println s!"Loading {external.size} dependencies for {checked} declarations"
  let env ← importModules external {}
  for name in env.header.moduleNames do
    if root.isPrefixOf name then
      throw <| IO.userError s!"Unexpected dependency on {name}"
  IO.println s!"Replaying {checked} constants from {names.size} modules and the root"
  discard <| env.toKernelEnv.replay decls
  IO.println "Kernel replay passed"
