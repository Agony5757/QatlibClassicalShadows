module

public import QatlibClassicalShadows.Papers.EquatStabSh25.LinearNNCircuit
public import QatlibClassicalShadows.Papers.EquatStabSh25.ReadoutParity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Section V Fig. 5(a) two-storey CZ state-injection noise transformation

[EquatStabSh25], §V and Fig. 5(a), teleports each long-range CZ gate from an
ancilla floor onto the main board via neighboring cross-floor CNOT gates,
ancilla `Z`-basis measurement, and classical conditional `Z` corrections.

Assuming ideal neighboring cross-floor CNOTs and classical corrections, we prove:
1. Without error on the ancilla CZ, the two-storey gadget realizes the exact
   main-board CZ unitary channel.
2. Any two-qubit Pauli error `(X^{e₁} Z^{f₁}) ⊗ (X^{e₂} Z^{f₂})` on the ancilla
   long-range CZ transforms deterministically (for every ancilla outcome
   `(s₁, s₂)`) into a pure dephasing operator `Z^{e₂ ⊕ f₁} ⊗ Z^{e₁ ⊕ f₂}` on the
   main board; the three nontrivial stabilizer errors `(X ⊗ Z, Z ⊗ X, Y ⊗ Y)`
   cancel completely.
3. Consequently, any two-qubit Pauli noise distribution on the ancilla CZ becomes
   a pure dephasing channel with total error rate at most the original Pauli error
   rate (strictly `4/5 η` for two-qubit depolarizing noise of rate `η`).
4. On an `n`-qubit equatorial circuit, pure `Z` dephasing errors commute with all
   diagonal CZ and phase layers without weight growth, and exit the Hadamard
   readout layer as an exact same-weight terminal bit-flip error `e`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators ComplexOrder
open Finset Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment
open QatlibClassicalShadows.Papers.EquatStabSh25.ReadoutParity

namespace QatlibClassicalShadows.Papers.EquatStabSh25.StateInjectionNoise

/-- Two-qubit computational basis type. -/
abbrev TwoQubit := Bool × Bool

/-- Two-qubit Pauli label `(e1, f1, e2, f2)` representing `(X^{e1} Z^{f1}) ⊗ (X^{e2} Z^{f2})`. -/
abbrev Pauli2Label := Bool × Bool × Bool × Bool

/-- Sign `(-1)^b : ℂ` for a Boolean parity bit `b`. -/
def bitSign (b : Bool) : ℂ := if b then -1 else 1

/-- Two-qubit Pauli operator `(X^{e1} Z^{f1}) ⊗ (X^{e2} Z^{f2})` on `TwoQubit`. -/
def pauli2 (e1 f1 e2 f2 : Bool) : Matrix TwoQubit TwoQubit ℂ :=
  Matrix.of fun y x =>
    if y = (xor x.1 e1, xor x.2 e2) then
      bitSign (xor (f1 && x.1) (f2 && x.2))
    else 0

/-- Two-qubit pure dephasing operator `Z^a ⊗ Z^b = pauli2 false a false b`. -/
def dephasing2 (a b : Bool) : Matrix TwoQubit TwoQubit ℂ :=
  Matrix.diagonal fun x => bitSign (xor (a && x.1) (b && x.2))

/-- Ideal two-qubit `CZ` gate on `TwoQubit`. -/
def cz2 : Matrix TwoQubit TwoQubit ℂ :=
  Matrix.diagonal fun x => bitSign (x.1 && x.2)

/-- Uniform two-qubit `|++⟩` ancilla state vector. -/
def plusPlusVec : TwoQubit → ℂ := fun _ => (1 / 2 : ℂ)

/-- Ancilla state vector after applying ideal `CZ` followed by Pauli error `(e1, f1, e2, f2)`
to `|++⟩`. -/
def ancillaState (e1 f1 e2 f2 : Bool) : TwoQubit → ℂ :=
  (pauli2 e1 f1 e2 f2 * cz2).mulVec plusPlusVec

private theorem bitSign_xor (a b : Bool) : bitSign (xor a b) = bitSign a * bitSign b := by
  cases a <;> cases b <;> norm_num [bitSign]

/-- Explicit amplitude of the noisy ancilla state `pauli2 e1 f1 e2 f2 · CZ |++⟩`. -/
theorem ancillaState_apply (e1 f1 e2 f2 : Bool) (u v : Bool) :
    ancillaState e1 f1 e2 f2 (u, v) =
      (1 / 2 : ℂ) * bitSign (xor ((xor u e1) && (xor v e2))
        (xor (f1 && (xor u e1)) (f2 && (xor v e2)))) := by
  unfold ancillaState
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, pauli2, cz2,
    Matrix.diagonal_apply, Matrix.of_apply, plusPlusVec]
  rw [Finset.sum_eq_single (xor u e1, xor v e2)]
  · rw [Finset.sum_eq_single (xor u e1, xor v e2)]
    · have hu : xor (xor u e1) e1 = u := by cases u <;> cases e1 <;> rfl
      have hv : xor (xor v e2) e2 = v := by cases v <;> cases e2 <;> rfl
      simp only [hu, hv, ↓reduceIte, bitSign_xor]
      ring
    · intro z _ hz
      simp [hz]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro z _ hz
    have hne : (u, v) ≠ (xor z.1 e1, xor z.2 e2) := by
      intro heq
      apply hz
      rcases z with ⟨z1, z2⟩
      have h1 : u = xor z1 e1 := congrArg Prod.fst heq
      have h2 : v = xor z2 e2 := congrArg Prod.snd heq
      subst h1; subst h2
      ext
      · cases z1 <;> cases e1 <;> rfl
      · cases z2 <;> cases e2 <;> rfl
    have hsum : (∑ w : TwoQubit,
        (if (u, v) = (xor w.1 e1, xor w.2 e2) then
          bitSign (xor (f1 && w.1) (f2 && w.2)) else 0) *
        (if w = z then bitSign (w.1 && w.2) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hw : w = z
      · subst hw
        simp only [hne, ↓reduceIte, zero_mul]
      · simp only [hw, ↓reduceIte, mul_zero]
    rw [hsum, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Induced main-board Kraus operator of the Fig. 5(a) two-storey state-injection gadget
for ancilla Pauli error `(e1, f1, e2, f2)` and ancilla `Z`-measurement outcome `(s1, s2)`:
cross-floor `CNOT_{m1→a1} ⊗ CNOT_{m2→a2}` maps `|x, y⟩|u, v⟩ ↦ |x, y⟩|u ⊕ x, v ⊕ y⟩`,
projecting ancillas onto `(s1, s2)` selects `(u, v) = (x ⊕ s1, y ⊕ s2)`, and classical
feedforward applies `Z^{s2} ⊗ Z^{s1}` to the main board. -/
def injectionKraus (e1 f1 e2 f2 s1 s2 : Bool) : Matrix TwoQubit TwoQubit ℂ :=
  dephasing2 s2 s1 *
    Matrix.diagonal fun xy => ancillaState e1 f1 e2 f2 (xor xy.1 s1, xor xy.2 s2)

/-- Outcome-dependent global sign factor `±1` of `injectionKraus`. -/
def injectionGlobalSign (e1 f1 e2 f2 s1 s2 : Bool) : ℂ :=
  bitSign (xor ((xor s1 e1) && (xor s2 e2))
    (xor (f1 && (xor s1 e1)) (f2 && (xor s2 e2))))

private theorem injection_phase_bool_eq :
    ∀ e1 f1 e2 f2 s1 s2 a b : Bool,
      xor (xor (s2 && a) (s1 && b))
          (xor ((xor (xor a s1) e1) && (xor (xor b s2) e2))
            (xor (f1 && xor (xor a s1) e1) (f2 && xor (xor b s2) e2))) =
      xor (xor ((xor s1 e1) && (xor s2 e2))
            (xor (f1 && xor s1 e1) (f2 && xor s2 e2)))
          (xor (xor ((xor e2 f1) && a) ((xor e1 f2) && b)) (a && b)) := by
  decide

/-- Fig. 5(a) core Kraus reduction: for every two-qubit Pauli error `(e1, f1, e2, f2)` on
the ancilla CZ and every ancilla readout `(s1, s2)`, the induced main-board Kraus operator
is `(1/2) * (±1) * (Z^{e2 ⊕ f1} ⊗ Z^{e1 ⊕ f2}) · CZ`. -/
theorem injectionKraus_eq_dephasing (e1 f1 e2 f2 s1 s2 : Bool) :
    injectionKraus e1 f1 e2 f2 s1 s2 =
      ((1 / 2 : ℂ) * injectionGlobalSign e1 f1 e2 f2 s1 s2) •
        (dephasing2 (xor e2 f1) (xor e1 f2) * cz2) := by
  ext y x
  simp only [injectionKraus, dephasing2, cz2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.smul_apply, smul_eq_mul, ancillaState_apply, injectionGlobalSign]
  by_cases h : y = x
  · subst h
    rcases y with ⟨a, b⟩
    simp only [↓reduceIte]
    have hbool := injection_phase_bool_eq e1 f1 e2 f2 s1 s2 a b
    have hsign := congrArg bitSign hbool
    simp only [bitSign_xor] at hsign ⊢
    linear_combination (1 / 2 : ℂ) * hsign
  · simp [h]

/-- CPTP trace-preservation of the four two-storey state-injection Kraus operators. -/
theorem injectionKraus_trace_preserving (e1 f1 e2 f2 : Bool) :
    ∑ s : TwoQubit, (injectionKraus e1 f1 e2 f2 s.1 s.2)ᴴ * injectionKraus e1 f1 e2 f2 s.1 s.2 = 1 := by
  have hunit (a b : Bool) :
      (dephasing2 a b * cz2)ᴴ * (dephasing2 a b * cz2) = 1 := by
    ext y x
    simp only [dephasing2, cz2, Matrix.diagonal_mul_diagonal, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_apply, Matrix.one_apply, bitSign]
    by_cases h : y = x
    · subst h
      simp only [↓reduceIte, Pi.star_apply]
      split_ifs <;> norm_num
    · simp [h]
  have hterm (s : TwoQubit) :
      (injectionKraus e1 f1 e2 f2 s.1 s.2)ᴴ * injectionKraus e1 f1 e2 f2 s.1 s.2 =
        (1 / 4 : ℂ) • (1 : Matrix TwoQubit TwoQubit ℂ) := by
    rw [injectionKraus_eq_dephasing, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hunit]
    congr 1
    simp only [injectionGlobalSign, bitSign]
    split_ifs <;> norm_num
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card TwoQubit = 4 := by decide
  rw [hcard, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

/-- Main-board quantum channel induced by the Fig. 5(a) two-storey gadget under ancilla
Pauli error `(e1, f1, e2, f2)`. -/
def injectionChannel (e1 f1 e2 f2 : Bool) (ρ : Matrix TwoQubit TwoQubit ℂ) :
    Matrix TwoQubit TwoQubit ℂ :=
  ∑ s : TwoQubit,
    injectionKraus e1 f1 e2 f2 s.1 s.2 * ρ * (injectionKraus e1 f1 e2 f2 s.1 s.2)ᴴ

/-- §V Fig. 5(a) Pauli-to-dephasing theorem: a fixed Pauli error `(e1, f1, e2, f2)` on the
ancilla CZ maps to exact pure dephasing `Z^{e2 ⊕ f1} ⊗ Z^{e1 ⊕ f2}` after ideal `CZ`. -/
theorem injectionChannel_eq_dephasing (e1 f1 e2 f2 : Bool) (ρ : Matrix TwoQubit TwoQubit ℂ) :
    injectionChannel e1 f1 e2 f2 ρ =
      dephasing2 (xor e2 f1) (xor e1 f2) * (cz2 * ρ * cz2ᴴ) *
        (dephasing2 (xor e2 f1) (xor e1 f2))ᴴ := by
  unfold injectionChannel
  have hterm (s : TwoQubit) :
      injectionKraus e1 f1 e2 f2 s.1 s.2 * ρ * (injectionKraus e1 f1 e2 f2 s.1 s.2)ᴴ =
        (1 / 4 : ℂ) • (dephasing2 (xor e2 f1) (xor e1 f2) * (cz2 * ρ * cz2ᴴ) *
          (dephasing2 (xor e2 f1) (xor e1 f2))ᴴ) := by
    rw [injectionKraus_eq_dephasing, Matrix.smul_mul, Matrix.conjTranspose_smul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have hcoeff : star ((1 / 2 : ℂ) * injectionGlobalSign e1 f1 e2 f2 s.1 s.2) *
        ((1 / 2 : ℂ) * injectionGlobalSign e1 f1 e2 f2 s.1 s.2) = (1 / 4 : ℂ) := by
      simp only [injectionGlobalSign, bitSign]
      split_ifs <;> norm_num
    rw [hcoeff, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card TwoQubit = 4 := by decide
  rw [hcard, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

/-- Ideal (noiseless) Fig. 5(a) gadget executes the exact main-board `CZ` unitary channel. -/
theorem injectionChannel_ideal (ρ : Matrix TwoQubit TwoQubit ℂ) :
    injectionChannel false false false false ρ = cz2 * ρ * cz2ᴴ := by
  rw [injectionChannel_eq_dephasing]
  have hid : dephasing2 false false = 1 := by
    ext y x
    simp [dephasing2, bitSign, Matrix.diagonal_apply, Matrix.one_apply]
  simp [hid]

/-- Stabilizer cancellation: any ancilla Pauli error satisfying `e2 = f1` and `e1 = f2`
(`I ⊗ I`, `X ⊗ Z`, `Z ⊗ X`, `Y ⊗ Y`) produces a completely noiseless `CZ` on the main board. -/
theorem injectionChannel_stabilizer_noiseless (e1 f1 e2 f2 : Bool)
    (h1 : xor e2 f1 = false) (h2 : xor e1 f2 = false) (ρ : Matrix TwoQubit TwoQubit ℂ) :
    injectionChannel e1 f1 e2 f2 ρ = cz2 * ρ * cz2ᴴ := by
  rw [injectionChannel_eq_dephasing, h1, h2]
  have hid : dephasing2 false false = 1 := by
    ext y x
    simp [dephasing2, bitSign, Matrix.diagonal_apply, Matrix.one_apply]
  simp [hid]

/-- Map from an ancilla two-qubit Pauli error to the resulting main-board dephasing pattern. -/
def pauliToDephasing (e : Pauli2Label) : TwoQubit :=
  (xor e.2.2.1 e.2.1, xor e.1 e.2.2.2)

/-- Induced pure dephasing probability distribution on `TwoQubit` from an arbitrary
two-qubit Pauli noise distribution `p` on the ancilla CZ gate. -/
def inducedDephasingProb (p : FinDist Pauli2Label) (ab : TwoQubit) : ℝ :=
  ∑ e : Pauli2Label, if pauliToDephasing e = ab then p.prob e else 0

/-- Main-board noisy CZ channel induced by Pauli noise `p` on the ancilla floor. -/
def noisyInjectionChannel (p : FinDist Pauli2Label) (ρ : Matrix TwoQubit TwoQubit ℂ) :
    Matrix TwoQubit TwoQubit ℂ :=
  ∑ e : Pauli2Label, (p.prob e : ℂ) • injectionChannel e.1 e.2.1 e.2.2.1 e.2.2.2 ρ

theorem inducedDephasingProb_nonneg (p : FinDist Pauli2Label) (ab : TwoQubit) :
    0 ≤ inducedDephasingProb p ab :=
  Finset.sum_nonneg fun e _ => by
    split_ifs
    · exact p.nonneg e
    · exact le_rfl

theorem inducedDephasingProb_sum_one (p : FinDist Pauli2Label) :
    ∑ ab : TwoQubit, inducedDephasingProb p ab = 1 := by
  unfold inducedDephasingProb
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, p.sum_one]

/-- §V Fig. 5(a) stochastic Pauli-to-dephasing theorem: any Pauli noise channel `p` on the
ancilla long-range CZ becomes an exact pure dephasing channel after ideal `CZ`. -/
theorem noisyInjectionChannel_eq_dephasing (p : FinDist Pauli2Label)
    (ρ : Matrix TwoQubit TwoQubit ℂ) :
    noisyInjectionChannel p ρ =
      ∑ ab : TwoQubit, (inducedDephasingProb p ab : ℂ) •
        (dephasing2 ab.1 ab.2 * (cz2 * ρ * cz2ᴴ) * (dephasing2 ab.1 ab.2)ᴴ) := by
  unfold noisyInjectionChannel inducedDephasingProb
  simp_rw [injectionChannel_eq_dephasing]
  have hfiber :
      (∑ e : Pauli2Label, (p.prob e : ℂ) •
        (dephasing2 (xor e.2.2.1 e.2.1) (xor e.1 e.2.2.2) * (cz2 * ρ * cz2ᴴ) *
          (dephasing2 (xor e.2.2.1 e.2.1) (xor e.1 e.2.2.2))ᴴ)) =
      ∑ ab : TwoQubit, ∑ e ∈ Finset.univ.filter (fun e : Pauli2Label => pauliToDephasing e = ab),
        (p.prob e : ℂ) • (dephasing2 ab.1 ab.2 * (cz2 * ρ * cz2ᴴ) * (dephasing2 ab.1 ab.2)ᴴ) := by
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := pauliToDephasing)]
    refine Finset.sum_congr rfl fun ab _ => Finset.sum_congr rfl fun e he => ?_
    have hab : pauliToDephasing e = ab := (Finset.mem_filter.mp he).2
    rw [← hab]
    rfl
  rw [hfiber]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [← Finset.sum_smul, Complex.ofReal_sum, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

/-- The main-board dephasing error rate `1 - q(0,0)` never exceeds the ancilla CZ total
Pauli error rate `1 - p(I ⊗ I)` (stabilizer errors are absorbed noiselessly). -/
theorem inducedDephasing_error_le (p : FinDist Pauli2Label) :
    1 - inducedDephasingProb p (false, false) ≤ 1 - p.prob (false, false, false, false) := by
  have hge : p.prob (false, false, false, false) ≤ inducedDephasingProb p (false, false) := by
    unfold inducedDephasingProb
    have hmem : (false, false, false, false) ∈ (Finset.univ : Finset Pauli2Label) := Finset.mem_univ _
    have hle := Finset.single_le_sum (f := fun e : Pauli2Label =>
        if pauliToDephasing e = (false, false) then p.prob e else 0)
      (fun e _ => by split_ifs; exact p.nonneg e; exact le_rfl) hmem
    simpa [pauliToDephasing] using hle
  linarith

/-- Two-qubit depolarizing Pauli noise of rate `η ∈ [0, 1]`: probability `1 - η` on
`I ⊗ I` and `η / 15` on each of the 15 nontrivial two-qubit Paulis. -/
def depolarizing2Dist (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) : FinDist Pauli2Label where
  prob e := if e = (false, false, false, false) then 1 - η else η / 15
  nonneg e := by
    split_ifs
    · linarith
    · linarith
  sum_one := by
    have hcard : Fintype.card Pauli2Label = 16 := by decide
    have hsplit : (∑ e : Pauli2Label,
        if e = (false, false, false, false) then 1 - η else η / 15) =
        (1 - η) + ∑ e ∈ Finset.univ.erase (false, false, false, false), (η / 15) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (false, false, false, false))]
      simp only [↓reduceIte]
      refine congrArg ((1 - η) + ·) (Finset.sum_congr rfl fun e he => ?_)
      simp [(Finset.mem_erase.mp he).1]
    rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hcard]
    norm_num
    ring

/-- For two-qubit depolarizing noise of rate `η` on the ancilla CZ, state injection
reduces the main-board pure dephasing error rate to `4 / 5 * η` (with `4 / 15 * η` on
each nontrivial `Z` pattern `Z ⊗ I`, `I ⊗ Z`, `Z ⊗ Z`). -/
theorem depolarizing2_induced_dephasing (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    inducedDephasingProb (depolarizing2Dist η h0 h1) (false, false) = 1 - 4 / 5 * η ∧
      1 - inducedDephasingProb (depolarizing2Dist η h0 h1) (false, false) = 4 / 5 * η ∧
      ∀ ab : TwoQubit, ab ≠ (false, false) →
        inducedDephasingProb (depolarizing2Dist η h0 h1) ab = 4 / 15 * η := by
  have heval (a b : Bool) :
      inducedDephasingProb (depolarizing2Dist η h0 h1) (a, b) =
        if (a, b) = (false, false) then 1 - 4 / 5 * η else 4 / 15 * η := by
    simp only [inducedDephasingProb, depolarizing2Dist, pauliToDephasing, Fintype.sum_prod_type]
    cases a <;> cases b <;> simp <;> ring
  refine ⟨by simpa using heval false false, by rw [heval false false]; simp, ?_⟩
  intro ⟨a, b⟩ hab
  simp [heval, hab]

section MultiQubitDephasingCommutation

/-- `n`-qubit pure `Z` dephasing Pauli operator `Z^e = ⊗_i Z^{e_i}` as a diagonal matrix. -/
def zErrorMatrix {n : ℕ} (e : Fin n → Bool) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun z => ∏ i : Fin n, if e i && z i then (-1 : ℂ) else 1

/-- Pure `Z` dephasing errors commute with every diagonal CZ / phase layer without
altering their support or Hamming weight. -/
theorem zError_comm_diagonal {n : ℕ} (e : Fin n → Bool) (φ : (Fin n → Bool) → ℂ) :
    zErrorMatrix e * Matrix.diagonal φ = Matrix.diagonal φ * zErrorMatrix e := by
  simp only [zErrorMatrix, Matrix.diagonal_mul_diagonal]
  congr 1
  funext z
  ring

/-- Row-flip permutation matrix corresponding to XORing terminal readout outcomes by `e`. -/
def readoutFlipMatrix {n : ℕ} (e : Fin n → Bool) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun p q => if q = flipped p e then 1 else 0

/-- §V weight-preservation theorem: a pure `Z` dephasing error `Z^e` occurring anywhere in
the diagonal CZ/phase section commutes to the Hadamard layer and exits as an exact
same-weight terminal XOR bit-flip `p ↦ flipped p e` on the equatorial readout circuit
`complexCircuit s`. -/
theorem zError_through_complexCircuit {n : ℕ} (s : ComplexSeed (Fin n)) (e : Fin n → Bool) :
    complexCircuit s * zErrorMatrix e = readoutFlipMatrix e * complexCircuit s := by
  ext p z
  have hrow : (readoutFlipMatrix e * complexCircuit s) p z = complexCircuit s (flipped p e) z := by
    simp only [Matrix.mul_apply, readoutFlipMatrix, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hrow]
  simp only [complexCircuit, zErrorMatrix, Matrix.mul_diagonal, Matrix.of_apply]
  have hchar :
      ((character (Finset.univ.filter fun i => p i = true) (fun i => !(z i)) : ℝ) : ℂ) *
        (∏ i : Fin n, if e i && z i then (-1 : ℂ) else 1) =
      ((character (Finset.univ.filter fun i => flipped p e i = true) (fun i => !(z i)) : ℝ) : ℂ) := by
    simp only [character, Finset.prod_filter, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hstep (a b c : Bool) :
        Complex.ofReal (if a = true then boolSign (!c) else 1) *
          (if (b && c) = true then (-1 : ℂ) else 1) =
        Complex.ofReal (if (xor a b) = true then boolSign (!c) else 1) := by
      cases a <;> cases b <;> cases c <;> simp [boolSign]
    simp only [flipped]
    exact hstep (p i) (e i) (z i)
  simp only [Complex.ofReal_div]
  calc
    ((character (Finset.univ.filter fun i => p i = true) (fun i => !(z i)) : ℝ) : ℂ) /
        ((Real.sqrt (Fintype.card (Fin n → Bool) : ℝ) : ℝ) : ℂ) *
      (starRingEnd ℂ) (complexPhase s z) *
      (∏ i : Fin n, if e i && z i then (-1 : ℂ) else 1)
      = (((character (Finset.univ.filter fun i => p i = true) (fun i => !(z i)) : ℝ) : ℂ) *
          (∏ i : Fin n, if e i && z i then (-1 : ℂ) else 1)) /
          ((Real.sqrt (Fintype.card (Fin n → Bool) : ℝ) : ℝ) : ℂ) *
        (starRingEnd ℂ) (complexPhase s z) := by ring
    _ = ((character (Finset.univ.filter fun i => flipped p e i = true) (fun i => !(z i)) : ℝ) : ℂ) /
          ((Real.sqrt (Fintype.card (Fin n → Bool) : ℝ) : ℝ) : ℂ) *
        (starRingEnd ℂ) (complexPhase s z) := by rw [hchar]

/-- Combining `zError_through_complexCircuit` with `ReadoutParity`: a pre-readout `Z^e`
dephasing error shifts the conditional Born probability of outcome `p` to `flipped p e`
with no error-weight amplification. -/
theorem zError_readout_prob {n : ℕ} (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (s : ComplexSeed (Fin n)) (e p : Fin n → Bool) :
    ((complexCircuit s * (zErrorMatrix e * ρ * (zErrorMatrix e)ᴴ) * (complexCircuit s)ᴴ) p p).re =
      complexReadoutProb ρ s (flipped p e) := by
  have h1 : complexCircuit s * (zErrorMatrix e * ρ * (zErrorMatrix e)ᴴ) * (complexCircuit s)ᴴ =
      (complexCircuit s * zErrorMatrix e) * ρ * (complexCircuit s * zErrorMatrix e)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [h1, zError_through_complexCircuit, complex_readout_diagonal]
  apply congrArg Complex.re
  have hrow : ∀ q, (readoutFlipMatrix e * complexCircuit s) p q = complexCircuit s (flipped p e) q := by
    intro q
    simp only [Matrix.mul_apply, readoutFlipMatrix, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hrow]

end MultiQubitDephasingCommutation

end QatlibClassicalShadows.Papers.EquatStabSh25.StateInjectionNoise
