module

import QatlibClassicalShadows.Papers.BrickShad23.GeneralSupportFrame
import Mathlib.Tactic.NormNum

open scoped Matrix ComplexOrder
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QatlibClassicalShadows.Papers.BrickShad23.LocalTwirl
open QatlibClassicalShadows.Papers.BrickShad23.PeriodicBounds
open QatlibClassicalShadows.Papers.BrickShad23.OpenTransfer
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
open QatlibClassicalShadows.Papers.BrickShad23.GeneralSupportFrame

-- 1. Single-qubit 24-element Clifford 2-design & Appendix A.1 Local Clifford frame (Eq. (48)).
example : IsUnitary2Design clifford1Dist clifford1Op :=
  clifford1_isUnitary2Design

private def pauliY1 : Pauli1 := (true, true)
private def word3_XYI : PauliWord 3 := ![pauliX1, pauliY1, pauliId1]
private def word3_XII : PauliWord 3 := ![pauliX1, pauliId1, pauliId1]

example : frameEntry (localCliffordDist 3) localCliffordOp word3_XYI word3_XYI = (1 / 9 : ℂ) := by
  rw [localClifford_frameEntry]
  have hw : pauliWeight word3_XYI = 2 := by decide
  simp [hw]
  norm_num

example : frameEntry (localCliffordDist 3) localCliffordOp word3_XII word3_XYI = 0 := by
  rw [localClifford_frameEntry]
  have hne : word3_XII ≠ word3_XYI := by decide
  simp [hne]

-- 2. Fig. 2 example (n = 10, k = 4): periodic brickwork with ṽ = [true, false, true, false, true]
--    wraps around the seam into runs of lengths [1, 2], giving Σ_ob(4) · Σ_ob(6) = (13/125)(17/625).
private def word10_fig2 : PauliWord 10 := fun q =>
  if q.val = 1 ∨ q.val = 5 ∨ q.val = 9 then pauliX1 else pauliId1

example {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (U : G → Op) (h2U : IsUnitary2Design μ U)
    (ν : FinDist H) (V : H → Op) (h2V : IsUnitary2Design ν V) :
    frameEntry (periodicBrickDist 4 μ ν) (periodicBrickOp U V) word10_fig2 word10_fig2 =
      (221 / 78125 : ℂ) := by
  have hbits : periodicSupportBits (k := 4) word10_fig2 = [true, false, true, false, true] := by
    decide
  have hsplit : periodicSupportBits (k := 4) word10_fig2 =
      [true] ++ false :: [true, false, true] := by
    rw [hbits]; rfl
  rw [periodicBrick_theorem1_runs (k := 4) μ U h2U ν V h2V word10_fig2 _ _ hsplit]
  have hruns : oneRuns ([true, false, true] ++ [true]) = [1, 2] := by decide
  unfold openRunProduct
  rw [hruns]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hf0 : openFactor 0 = 13 / 125 := open_n4_concrete_values.2.2.1
  have hf1 : openFactor 1 = 17 / 625 := by
    norm_num [openFactor, Qatlib.Papers.BrickShad23.TraceRecurrence.openTrace,
      Qatlib.Papers.BrickShad23.TraceRecurrence.openAux]
  rw [hf0, hf1]
  norm_num

-- 3. Off-diagonal Pauli orthogonality for general periodic and open brickwork frames.
example {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (U : G → Op) (h2U : IsUnitary2Design μ U)
    (ν : FinDist H) (V : H → Op) (h2V : IsUnitary2Design ν V) :
    frameEntry (periodicBrickDist 1 μ ν) (periodicBrickOp U V) word4_X0 word4_X01 = 0 ∧
      frameEntry (openBrickDist 1 μ ν) (openBrickOp U V) word4_X0 word4_X01 = 0 := by
  have hne : word4_X0 ≠ word4_X01 := by decide
  exact ⟨by rw [periodicBrick_frameEntry (k := 1) μ U h2U ν V h2V]; simp [hne],
         by rw [openBrick_frameEntry (k := 1) μ U h2U ν V h2V]; simp [hne]⟩

-- 4. Open-boundary idle-endpoint Theorem 1 match on n = 4 (I ⊗ X ⊗ I ⊗ I ↦ 13/125)
--    and all three machine-checked n = 4 errata counterexamples (endpoint & orientation).
private def word4_X1 : PauliWord 4 := fun q => if q.val = 1 then pauliX1 else pauliId1

example {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (U : G → Op) (h2U : IsUnitary2Design μ U)
    (ν : FinDist H) (V : H → Op) (h2V : IsUnitary2Design ν V) :
    frameEntry (openBrickDist 1 μ ν) (openBrickOp U V) word4_X1 word4_X1 = (13 / 125 : ℂ) ∧
      frameEntry (openBrickDist 1 μ ν) (openBrickOp U V) word4_X0 word4_X0 = (1 / 5 : ℂ) ∧
      frameEntry (openBrickDist 1 μ ν) (openBrickOp U V) word4_X01 word4_X01 = (9 / 125 : ℂ) ∧
      frameEntry (forwardPeriodicBrickDist 1 ν μ) (forwardPeriodicBrickOp V U)
        word4_X01 word4_X01 = (13 / 125 : ℂ) ∧
      frameEntry (periodicBrickDist 1 μ ν) (periodicBrickOp U V)
        word4_X01 word4_X01 = (33 / 625 : ℂ) ∧
      frameEntry (forwardOpenBrickDist 1 ν μ) (forwardOpenBrickOp V U)
        word4_X0 word4_X0 = (11 / 75 : ℂ) := by
  have h0 : word4_X1 (0 : Fin 4) = pauliId1 := by decide
  have hl : word4_X1 ⟨3, by omega⟩ = pauliId1 := by decide
  have hb1 : openSupportBits (k := 1) word4_X1 = [true] := by decide
  have hidle : frameEntry (openBrickDist 1 μ ν) (openBrickOp U V) word4_X1 word4_X1 =
      (13 / 125 : ℂ) := by
    rw [openBrick_idle_endpoints_theorem1 (k := 1) μ U h2U ν V h2V word4_X1 h0 hl,
      hb1, ← openChainVal_idle_eq_runProduct, open_n4_concrete_values.2.1]
    push_cast; rfl
  have herr := openBrick_n4_endpoint_errata μ U h2U ν V h2V
  have hper := forwardPeriodic_n4_orientation_erratum μ U h2U ν V h2V
  have hfwd := forwardOpenBrick_n4_first_wire ν V h2V μ U h2U
  exact ⟨hidle, herr.1, herr.2.2.1, hper.1, hper.2, hfwd⟩

-- 5. Unbiased single-snapshot Pauli estimators (Eqs. (6)–(7)) for both periodic & open brickwork
--    (including active-endpoint open observables via the corrected eigenvalue).
example {k : ℕ} {G H : Type} [Fintype G] [Fintype H]
    (μ : FinDist G) (U : G → Op) (h2U : IsUnitary2Design μ U)
    (ν : FinDist H) (V : H → Op) (h2V : IsUnitary2Design ν V)
    (ρ : Matrix (QubitWord (2 * (k + 1))) (QubitWord (2 * (k + 1))) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (v : PauliWord (2 * (k + 1))) :
    (snapshotLaw (periodicBrickDist k μ ν) (periodicBrickOp U V)
        (periodicBrickOp_unitary U V h2U.1 h2V.1) ρ hρ ht).expect
      (pauliScore (periodicBrickOp U V) v (chainMatrix (periodicSupportBits v)).trace) =
        ((pauliOp v * ρ).trace).re ∧
      (snapshotLaw (openBrickDist k μ ν) (openBrickOp U V)
          (openBrickOp_unitary U V h2U.1 h2V.1) ρ hρ ht).expect
        (pauliScore (openBrickOp U V) v
          (openChainVal
            (decide (v (0 : Fin (2 * (k + 1))) ≠ pauliId1))
            (decide (v ⟨2 * k + 1, by omega⟩ ≠ pauliId1))
            (openSupportBits v))) =
        ((pauliOp v * ρ).trace).re :=
  ⟨periodicBrick_pauliScore_unbiased μ U h2U ν V h2V ρ hρ ht v,
   openBrick_pauliScore_unbiased μ U h2U ν V h2V ρ hρ ht v⟩
