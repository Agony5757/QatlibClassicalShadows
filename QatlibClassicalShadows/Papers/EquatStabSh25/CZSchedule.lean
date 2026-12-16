module

public import QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
public import QatlibClassicalShadows.Papers.MinCliffMUB24.HankelRounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Equatorial all-to-all CZ rounds and local Pauli measurements

The sign encoding uses true for a zero coefficient. Group selected edges
by endpoint sum modulo the wire count. Each group is a matching, and the
product over the groups is the programmed phase of Algorithm 1.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators
open Finset
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.MinCliffMUB24.HankelRounds
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseReadout

namespace QatlibClassicalShadows.Papers.EquatStabSh25.CZSchedule

/-- A pair of distinct wires in increasing order. -/
abbrev Edge (n : ℕ) := { e : Fin n × Fin n // e.1 < e.2 }

/-- An upper-triangular coefficient gives its ordered two-wire gate. -/
def edgeGate {n : ℕ} (e : Edge n) : PhaseGate n :=
  ⟨e.val.1, e.val.2, e.property.le⟩

/-- Each selected edge is assigned to the round given by its endpoint sum modulo n. -/
def roundEdges {n : ℕ} (seed : PhaseCoefficients (Fin n) → Bool) (r : Fin n) :
    Finset (Edge n) :=
  (univ.filter fun e => seed (.inr e) = false).filter fun e => phaseRound (edgeGate e) = r

/-- The schedule includes exactly the selected CZ gates, one occurrence each. -/
theorem edge_mem_round {n : ℕ} (seed : PhaseCoefficients (Fin n) → Bool) (e : Edge n)
    (r : Fin n) :
    e ∈ roundEdges seed r ↔ seed (.inr e) = false ∧ phaseRound (edgeGate e) = r := by
  simp [roundEdges]

/-- Gates in one round can be executed together under all-to-all connectivity. -/
theorem round_wire_disjoint {n : ℕ} [NeZero n]
    (seed : PhaseCoefficients (Fin n) → Bool) (r wire : Fin n) (e f : Edge n)
    (he : e ∈ roundEdges seed r) (hf : f ∈ roundEdges seed r)
    (e_used : touches (edgeGate e) wire) (f_used : touches (edgeGate f) wire) :
    e = f := by
  have hs := ((edge_mem_round seed e r).mp he).2.trans ((edge_mem_round seed f r).mp hf).2.symm
  have same_gate := phase_round_conflict (edgeGate e) (edgeGate f) wire hs e_used f_used
  apply Subtype.ext
  exact Prod.ext (congrArg PhaseGate.low same_gate) (congrArg PhaseGate.high same_gate)

/-- The diagonal phase contributed by a selected CZ gate. -/
def czSign {n : ℕ} (e : Edge n) (z : Fin n → Bool) : ℝ :=
  if z e.val.1 && z e.val.2 then -1 else 1

/-- The n parallel rounds give precisely the product of the selected CZ phases. -/
theorem cz_schedule_product {n : ℕ} (seed : PhaseCoefficients (Fin n) → Bool) (z : Fin n → Bool) :
    (∏ r, ∏ e ∈ roundEdges seed r, czSign e z) =
      ∏ e : Edge n, if seed (.inr e) = false then czSign e z else 1 := by
  simp only [roundEdges]
  rw [Finset.prod_fiberwise, Finset.prod_filter]

/-- Adding the independent linear signs to the CZ schedule gives the real equatorial phase. -/
theorem phase_from_cz_schedule {n : ℕ} (seed : PhaseCoefficients (Fin n) → Bool) (z : Fin n → Bool) :
    phaseSign (liftPhase seed true) z =
      (∏ i, if z i then boolSign (seed (.inl i)) else 1) *
        ∏ r, ∏ e ∈ roundEdges seed r, czSign e z := by
  rw [cz_schedule_product]
  simp only [phaseSign, character, Finset.prod_filter, Fintype.prod_sum_type]
  simp [liftPhase, enabled, boolSign, czSign]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  by_cases hz : z e.val.1 = true ∧ z e.val.2 = true
  · by_cases hs : seed (.inr e) = true
    · simp [hz, hs]
    · simp [hz, Bool.eq_false_of_not_eq_true hs]
  · simp [hz]

end QatlibClassicalShadows.Papers.EquatStabSh25.CZSchedule

namespace QatlibClassicalShadows.Papers.EquatStabSh25.CZSchedule

open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment
open Matrix

variable {n : ℕ}

/-- The number of possible off-diagonal interactions. -/
theorem edge_card (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

/-- Each sampled binary coefficient selects exactly one gate slot across all rounds. -/
theorem round_gate_count (seed : PhaseCoefficients (Fin n) → Bool) :
    ∑ r, (roundEdges seed r).card =
      (univ.filter fun e : Edge n => seed (.inr e) = false).card := by
  simpa only [roundEdges, Finset.sum_const, smul_eq_mul, Nat.cast_id, mul_one] using
    Finset.sum_fiberwise (univ.filter fun e : Edge n => seed (.inr e) = false)
      (fun e => phaseRound (edgeGate e)) (fun _ => (1 : ℕ))

/-- The all-to-all implementation uses at most one CZ per unordered wire pair. -/
theorem cz_gate_bound (seed : PhaseCoefficients (Fin n) → Bool) :
    ∑ r, (roundEdges seed r).card ≤ n.choose 2 := by
  rw [round_gate_count, ← edge_card]
  exact Finset.card_le_univ _

/-- The real seed space has one bit per wire and one per unordered wire pair. -/
theorem real_seed_count (n : ℕ) :
    Fintype.card (PhaseCoefficients (Fin n) → Bool) = 2 ^ (n + n.choose 2) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_sum, Fintype.card_fin, edge_card]

/-- The complex phase needs one additional low bit per diagonal entry. -/
theorem complex_seed_count (n : ℕ) : Fintype.card (ComplexSeed (Fin n)) = 2 ^ (n + n.choose 2 + n) := by
  rw [Fintype.card_prod, real_seed_count, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_add]

/-- Local diagonal gates in Appendix A, Eq. (A18), acting on a one-bit basis vector. -/
def localPhase (zeroHigh low z : Bool) : ℂ :=
  if z then
    if zeroHigh then (if low then -Complex.I else 1) else (if low then Complex.I else -1)
  else 1

private theorem localPhase_eq (h l z : Bool) :
    localPhase h l z = ((if z then boolSign h else 1 : ℝ) : ℂ) *
      (starRingEnd ℂ) (Complex.I ^ (if l && z then (1 : ℤ) else 0)) := by
  cases h <;> cases l <;> cases z <;> simp [localPhase, boolSign, Complex.conj_I]

/-- Combining the sampled CZ rounds with the programmed local phases computes the
diagonal of the phase layer before Hadamard readout. -/
theorem complex_schedule_phase (s : ComplexSeed (Fin n)) (z : Fin n → Bool) :
    (starRingEnd ℂ) (complexPhase s z) =
      (∏ i, localPhase (s.1 (.inl i)) (s.2 i) (z i)) *
        ((∏ r, ∏ e ∈ roundEdges s.1 r, czSign e z : ℝ) : ℂ) := by
  simp only [complexPhase, phase_from_cz_schedule, Complex.ofReal_mul, Complex.ofReal_prod,
    map_mul, map_prod, Complex.conj_ofReal, localPhase_eq, Finset.prod_mul_distrib]
  ring

/-- The prescribed n rounds followed by local phases and the Walsh transform
realize the complex circuit used in the folded Born law. -/
theorem scheduled_circuit (s : ComplexSeed (Fin n)) :
    (Matrix.of fun p w =>
      ((character (Finset.univ.filter fun i => p i = true) (fun i => !(w i)) /
        Real.sqrt (Fintype.card (Fin n → Bool) : ℝ) : ℝ) : ℂ)) *
      Matrix.diagonal (fun z =>
        (∏ i, localPhase (s.1 (.inl i)) (s.2 i) (z i)) *
          ((∏ r, ∏ e ∈ roundEdges s.1 r, czSign e z : ℝ) : ℂ)) =
      complexCircuit s := by
  simp only [complexCircuit, complex_schedule_phase]

end QatlibClassicalShadows.Papers.EquatStabSh25.CZSchedule

namespace QatlibClassicalShadows.Papers.EquatStabSh25.CZSchedule

open Matrix
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout

/-- The one-wire Pauli observable, with the programmed sign accounting for the high bit. -/
def measuredPauli (zeroHigh low : Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun i j =>
    if i = j then 0
    else (boolSign zeroHigh : ℂ) * (if low then (if i then Complex.I else -Complex.I) else 1)

/-- The unnormalized one-wire row of the programmed phase followed by the Walsh transform. -/
def localRow (zeroHigh low p z : Bool) : ℂ :=
  (if p && z then -1 else 1) * localPhase zeroHigh low z

/-- The two local measurement rows are left eigenvectors of the signed Pauli X or Y. -/
theorem local_pauli_readout (h l p : Bool) :
    localRow h l p ᵥ* measuredPauli h l =
      (if p then (-1 : ℂ) else 1) • localRow h l p := by
  funext z
  cases h <;> cases l <;> cases p <;> cases z <;>
    simp [localRow, localPhase, measuredPauli, vecMul, dotProduct,
      boolSign, Complex.I_mul_I]

/-- A complex equatorial readout matrix entry factors into its one-wire Pauli
measurement rows and exactly the selected two-wire gates. -/
theorem complex_row_schedule {n : ℕ}
    (s : ComplexSeed (Fin n))
    (p z : Fin n → Bool) :
    complexCircuit s p z =
      (∏ i, localRow (s.1 (.inl i)) (s.2 i) (p i) (z i)) *
        ((∏ r, ∏ e ∈ roundEdges s.1 r, czSign e z : ℝ) : ℂ) /
          (Real.sqrt (Fintype.card (Fin n → Bool) : ℝ) : ℂ) := by
  rw [← scheduled_circuit, Matrix.mul_diagonal, Matrix.of_apply]
  have hw (i : Fin n) :
      ((if p i = true then boolSign (!(z i)) else 1 : ℝ) : ℂ) =
        if p i && z i then (-1 : ℂ) else 1 := by
    cases p i <;> cases z i <;> simp [boolSign]
  simp only [character, Finset.prod_filter, Complex.ofReal_div, Complex.ofReal_prod, hw,
    localRow, Finset.prod_mul_distrib]
  ring

end QatlibClassicalShadows.Papers.EquatStabSh25.CZSchedule
