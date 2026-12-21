import Lean
import Lean.Replay
import LeanExport.Parse

/-!
# Replay the Witt proof in the environment of the four-chart estimate

The selector only copies lines. The parser constructs a map of declarations.
Only Lean's kernel can insert these declarations into the resulting module.
The last step walks proof bodies and checks the axiom set of each conclusion.
-/

open Lean

private def roots : List Name := [
  `WittVanishing.Atlas.affineAbsLogHeight_lt,
  `WittVanishing.inVanishingRange_top,
  `WittVanishing.instHasSmallInterpolants
]

private def baseEnv : IO Environment :=
  importModules #[{module := `Schinzel}] {}

/-- The names determine which dependencies need to be read from the export.
Compatibility of already present constants is tested by the kernel in replay. -/
private def listNames : IO Unit := do
  for data in (← baseEnv).header.moduleData do
    for n in data.constNames do
      IO.println (n.toString false)

/-- Reject postulates, unsafe code and partial declarations before replay.
In particular, a declaration missing from the local environment cannot enter
through a declaration of its statement alone. -/
private def replay (out : System.FilePath) : IO Unit := do
  let env ← baseEnv
  let data ← LeanExport.parseStream (← IO.getStdin)
  for n in roots do
    unless data.constMap.contains n do
      throw <| IO.userError s!"ABC proof missing: {n}"
  for (n, ci) in data.constMap do
    if env.contains n || ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Unsafe, partial or duplicate declaration: {n}"
    if let .axiomInfo _ := ci then throw <| IO.userError s!"Axiom rejected: {n}"
  IO.eprintln s!"Replaying {data.constMap.size} declarations"
  let kernel ← env.toKernelEnv.replay data.constMap
  for n in data.constOrder do
    unless (kernel.find? n).isSome do
      throw <| IO.userError s!"Replay missed {n}"
  let linked := (Environment.ofKernelEnv kernel).setMainModule `UpstreamWitt
  writeModule linked out (writeIR := false)
  IO.eprintln "Witt proof replay passed"

/-- Inspect the complete dependency graph, independently of the cache used
by `#print axioms`. Reject missing constants as well as extra axioms. -/
private def audit (mainOnly : Bool) : IO Unit := do
  let env ← importModules #[{module := `LinkedWitt}] {}
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let mut todo := if mainOnly then [`Schinzel.theoremA] else [
    `Schinzel.Witt.LineAtlas.affineVanishing,
    `Schinzel.Witt.LineAtlas.asymmetric_height_unconditional,
    `Schinzel.Witt.LineAtlas.critical_loss_unconditional,
    `Schinzel.Witt.LineAtlas.critical_values_isLittleO,
    `Schinzel.Witt.LineAtlas.surviving_contacts_isLittleO,
    `Schinzel.Critical.Chart.critical_values_on_chart,
    `Schinzel.rational_ramification,
    `Schinzel.root_discriminant_lower_bound,
    `Schinzel.theoremA_two,
    `Schinzel.theoremA,
    `Schinzel.schinzel_factorization,
    `Schinzel.theoremA_of_surface_contacts,
    `Schinzel.theoremA_of_local_splitting,
    `Schinzel.theoremA_support_rank_le_two,
    `Schinzel.theoremA_of_local_geometry,
    `Schinzel.Witt.ArithmeticPlaces.grouped_contact_le
  ]
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  while let n :: more := todo do
    todo := more
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw <| IO.userError s!"Missing dependency {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Unsafe or partial dependency: {n}"
    if let .axiomInfo _ := ci then
      unless permitted.contains n do throw <| IO.userError s!"Axiom rejected: {n}"
      axioms := axioms.insert n
    todo := ci.getUsedConstantsAsSet.toList ++ todo
  for n in roots do
    unless seen.contains n do throw <| IO.userError s!"Unused upstream theorem: {n}"
  if mainOnly then
    for n in [`Schinzel.Toric.abhyankar_jung, `Schinzel.surfaceBounds] do
      unless seen.contains n do throw <| IO.userError s!"Missing geometric theorem: {n}"
  let label := if mainOnly then "Schinzel.theoremA" else "Linked endpoints"
  IO.println s!"{label}: checked {seen.toList.length} dependencies. Axioms: {axioms.toList}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  match args with
  | ["list"] => listNames
  | ["replay", out] => replay out
  | ["audit"] => audit true *> audit false
  | _ => throw <| IO.userError "Usage: WittLink {list | replay FILE | audit}"
