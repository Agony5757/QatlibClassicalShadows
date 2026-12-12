module

import Lean
import all QatlibQuantumShadowsC03Batch01.Papers.BrickShad23.PeriodicBounds
import all QatlibQuantumShadowsC03Batch01.Papers.EquatStabSh25.PairedConfidence
import all QatlibQuantumShadowsC03Batch01.Papers.MinCliffMUB24.ShadowMoments

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut declarations := 0
  let mut modules := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    unless (`QatlibQuantumShadowsC03Batch01).isPrefixOf modName do continue
    modules := modules + 1
    for decl in data.constNames do
      declarations := declarations + 1
      let axioms ← collectAxioms decl
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"unexpected axiom '{axiomName}' in '{decl}'"
  if declarations == 0 then
    throwError "no project declarations audited"
  IO.println s!"AXIOM_AUDIT_OK modules={modules} declarations={declarations}"
