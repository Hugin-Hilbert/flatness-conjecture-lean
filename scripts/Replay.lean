import Lean.Replay
import Lean.CoreM

/-! Replay the declarations using the kernel API used by leanchecker.
Import the external dependencies once, then add one local module at a time.
This avoids keeping hundreds of separate mathlib environments in memory. -/
open Lean

private def projectModule (m : Name) : Bool :=
  [`Flatness, `OAI.Analysis.Mahler, `CslibFrontier, `TS, `TSBridge,
      `Catlin, `CConvexGromov].any fun p => p.isPrefixOf m

private structure Plan where
  seen : NameSet := {}
  base : Array Import := #[]
  files : Array (Name × ModuleData) := #[]

private partial def visit (m : Name) : StateT Plan IO Unit := do
  if (← get).seen.contains m then return
  modify fun p => { p with seen := p.seen.insert m }
  unless projectModule m do
    unless m == `Init || (`Mathlib).isPrefixOf m do
      throw <| IO.userError s!"Unexpected external module {m}"
    modify fun p => { p with base := p.base.push { module := m } }
    return
  let (data, _) ← readModuleData (← findOLean m)
  if data.isModule then
    throw <| IO.userError s!"Split .olean files require private module data: {m}"
  for i in data.imports do visit i.module
  modify fun p => { p with files := p.files.push (m, data) }

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (_, plan) ← (visit `Flatness).run {}
  let mut env ← importModules plan.base {}
  if env.header.moduleNames.any projectModule then
    throw <| IO.userError "A project module was present in the base environment"
  let mut count := 0
  let mut auxiliaries := 0
  for (m, data) in plan.files do
    let mut constants : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      -- The compiler emits an unsafe executable companion to some recursive
      -- definitions. The logical definition itself goes through the kernel.
      if ci.isPartial && ci.name.getString! == "_unsafe_rec" &&
          data.constNames.contains ci.name.getPrefix then
        auxiliaries := auxiliaries + 1
        continue
      if ci.isAxiom || ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"Cannot replay {ci.name} in {m}"
      constants := constants.insert ci.name ci
    env ← env.replay constants
    for (name, _) in constants do
      unless (env.toKernelEnv.find? name).isSome do
        throw <| IO.userError s!"Kernel did not receive {name} in {m}"
    count := count + constants.size
    IO.println s!"replaying {m}"
  for n in [`Flatness.LRR.rank, `Flatness.LRR.constants, `Flatness.LRR.growth,
      `Flatness.Elementary.unconditional, `Flatness.Elementary.rank, `Flatness.Elementary.growth,
      `Flatness.local_data, `Flatness.volume_product, `Flatness.Weighted.hormander_scalar,
      `Flatness.dimension_le_Flt, `Flatness.harmonic_le_C_KL] do
    unless (env.toKernelEnv.find? n).any (·.isTheorem) do throw <| IO.userError s!"Missing theorem {n}"
  IO.println s!"Excluded {auxiliaries} compiler-generated recursion helpers."
  IO.println s!"Kernel replay completed for {count} declarations in {plan.files.size} modules."
