module

import QatlibClassicalShadows.Papers.MinCliffMUB24.CubicField
import QatlibClassicalShadows.Papers.MinCliffMUB24.FieldMoments
import QatlibClassicalShadows.Papers.MinCliffMUB24.GateMatrix
import Mathlib.Tactic.NormNum

open QatlibClassicalShadows.Papers.MinCliffMUB24.FieldTableau
open QatlibClassicalShadows.Papers.MinCliffMUB24.ThreeWireMasks
open QatlibClassicalShadows.Papers.MinCliffMUB24.CubicField
open QatlibClassicalShadows.Papers.MinCliffMUB24.CliffordPhases
open QatlibClassicalShadows.Papers.MinCliffMUB24.FieldMeasurement
open QatlibClassicalShadows.Papers.MinCliffMUB24.GateMatrix
open QatlibClassicalShadows.Papers.MinCliffMUB24.MatrixMoments
open QatlibClassicalShadows.Papers.MinCliffMUB24.FieldMoments

-- The published three-wire generator feeds the actual S/CZ/H circuit.
example (b x : Word 3) : circuit (mask cubicBasis 0 (alpha^2)) b x =
    circuit (generators 2) b x := by
  have h := cubic_masks (2 : Fin 3)
  exact congrArg (fun D => circuit D b x) h

-- Distinct circuit settings, including the Z setting, have squared overlap 1/8.
example (a j : Fin 9) (different : j ≠ a) (x y : Fin 8) :
    ((fieldFrame cubicBasis 0).atom a x * (fieldFrame cubicBasis 0).atom j y).trace = 1/8 := by
  rw [field_gram]
  norm_num [different]

-- End-to-end variance for the cubic-field measurement, without a supplied MUB witness.
example (t : Outcome 8) : (atomLaw (fieldFrame cubicBasis 0) t).variance
    (fun x => 9 * overlap (fieldFrame cubicBasis 0) (centeredAtom (fieldFrame cubicBasis 0) t) x) =
      49/8 := by
  have h := field_fidelity cubicBasis 0 t
  norm_num at h
  exact h
