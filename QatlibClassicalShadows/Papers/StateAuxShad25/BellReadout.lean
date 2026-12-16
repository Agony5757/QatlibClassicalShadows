/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# State-based classical shadows and the ordered Bell outcomes

The fixed arXiv:2507.10362v1, physical p. 13, Proposition 4.3, applies a
registerwise CNOT with the input as control, then a Hadamard layer on the
input. The matrix readout uses the ordered pair `(z,x)`. The measured
diagonal is the source's conjugated Pauli-shifted auxiliary quadratic
form scaled by the inverse input dimension.
-/

@[expose] public section

namespace Qatlib.Papers.StateAuxShad25.BellReadout

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

/-- XOR the computational-basis strings componentwise. -/
def xorReg {n : ℕ} (a x : Reg n) : Reg n := fun i => a i ^^ x i

/-- Simultaneous CNOT takes the first register as control and the second as target. -/
def cnotPair {n : ℕ} (q : Reg n × Reg n) : Reg n × Reg n :=
  (q.1, xorReg q.2 q.1)

/-- The parallel CNOT layer is its own inverse. -/
theorem cnot_pair_involutive (n : ℕ) : Function.Involutive (@cnotPair n) := by
  intro p
  refine Prod.ext rfl ?_
  change xorReg (xorReg p.2 p.1) p.1 = p.2
  funext i
  simp [xorReg]

/-- The two-register Bell word applies CNOTs first and Hadamards on the input second. -/
noncomputable def bellWord (n : ℕ) : Circuit (Reg n × Reg n) :=
  [.gate (permMatrix cnotPair), .gate (TensorGate (HadamardN n) 1)]

/-- The matrix of the source word in output order `(z,x)`. -/
noncomputable def bellMatrix (n : ℕ) : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ :=
  TensorGate (HadamardN n) 1 * permMatrix cnotPair

/-- Both layers in the Bell word are unitary. -/
theorem bell_matrix_unitary (n : ℕ) : bellMatrix n ∈ Matrix.unitaryGroup (Reg n × Reg n) ℂ :=
  mul_mem (tensorGate_unitary (hadamardN_unitary n) (one_mem _))
    (permMatrix_unitary (cnot_pair_involutive n))

/-- The Bell matrix is the actual two-layer circuit action on every input. -/
theorem bell_word_apply {n : ℕ} (s : QState (Reg n × Reg n)) :
    Run (1 : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ) (bellWord n) s =
      ApplyGate (bellMatrix n) s := by
  change ApplyGate (TensorGate (HadamardN n) 1) (ApplyGate (permMatrix cnotPair) s) = _
  exact (Matrix.mulVec_mulVec _ _ _)

/-- The input-pair amplitude contributes exactly when its XOR equals the observed target. -/
theorem bell_matrix_entry {n : ℕ} (z x a b : Reg n) :
    bellMatrix n (z, x) (a, b) = if x = xorReg b a then HadamardN n z a else 0 := by
  classical
  rw [bellMatrix, Matrix.mul_apply]
  simp only [permMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [cnotPair, tensorGate_apply, Matrix.one_apply]
  split <;> simp

/-- The input bitstring carries the product sign obtained from the reported Hadamard bits. -/
def walshSign {n : ℕ} (z a : Reg n) : ℂ :=
  ∏ i, if z i && a i then (-1 : ℂ) else 1

/-- The real Walsh sign is unchanged by complex conjugation. -/
theorem walsh_sign_star {n : ℕ} (z a : Reg n) : star (walshSign z a) = walshSign z a := by
  rw [walshSign, star_prod]
  congr 1
  funext i
  split <;> simp

/-- The common coefficient of the tensor Hadamard is one inverse square root per bit. -/
noncomputable def hadScale (n : ℕ) : ℂ := ((Real.sqrt 2 : ℂ)⁻¹) ^ n

/-- The tensor Hadamard has the Walsh signs and the common normalized coefficient. -/
theorem hadamard_entry {n : ℕ} (z a : Reg n) :
    HadamardN n z a = hadScale n * walshSign z a := by
  exact hadamardN_apply z a

/-- The effective input ket conjugates the auxiliary amplitude and uses the observed XOR and Walsh signs. -/
noncomputable def effKet {n : ℕ} (z x : Reg n) (aux : QState (Reg n)) : QState (Reg n) :=
  fun a => walshSign z a * star (aux (xorReg x a))

/-- The actual Bell circuit amplitude is the scaled inner product with the effective ket. -/
theorem bell_word_amplitude {n : ℕ} (input aux : QState (Reg n)) (z x : Reg n) :
    Run (1 : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ)
      (bellWord n) (TensorState input aux) (z, x) =
        hadScale n * ∑ a, star (effKet z x aux a) * input a := by
  classical
  rw [bell_word_apply]
  simp only [ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, TensorState]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have xor_iff (b : Reg n) : x = xorReg b a ↔ b = xorReg x a := by
    constructor <;> intro h
    · subst x
      funext i
      simp [xorReg]
    · subst b
      funext i
      simp [xorReg]
  simp only [bell_matrix_entry, xor_iff, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, effKet, star_mul, star_star, walsh_sign_star, hadamard_entry]
  ring

/-- The squared normalizing coefficient of the Bell word is the inverse input dimension. -/
theorem had_scale_norm_sq (n : ℕ) : ‖hadScale n‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
  have h : ‖((Real.sqrt 2 : ℂ)⁻¹)‖ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (by norm_num)]
  rw [hadScale, norm_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul, h, inv_pow]

/-- The measured Bell label has the source probability on all pure register inputs. -/
theorem bell_word_born {n : ℕ} (input aux : QState (Reg n)) (z x : Reg n) :
    BornProb (Run (1 : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ)
      (bellWord n) (TensorState input aux)) (z, x) =
        ((2 : ℝ) ^ n)⁻¹ * ‖∑ a, star (effKet z x aux a) * input a‖ ^ 2 := by
  rw [BornProb, bell_word_amplitude, norm_mul, mul_pow, had_scale_norm_sq]

/-- The measured Bell law has total mass one for independently prepared normalized inputs. -/
theorem bell_word_total {n : ℕ} {input aux : QState (Reg n)}
    (hi : Normalized input) (ha : Normalized aux) :
    (∑ label, BornProb (Run (1 : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ)
      (bellWord n) (TensorState input aux)) label) = 1 := by
  rw [bell_word_apply]
  exact bornProb_sum_eq_one (normalized_applyGate (bell_matrix_unitary n)
    (normalized_tensorState hi ha))

/-- Prepare the independent pure auxiliary on the second register without changing the first index. -/
noncomputable def withAux {n : ℕ} (aux : QState (Reg n)) :
    Matrix (Reg n × Reg n) (Reg n) ℂ :=
  fun p a => if p.1 = a then aux p.2 else 0

/-- Preparing the auxiliary after a computational input gives their physical tensor product. -/
theorem with_aux_ket {n : ℕ} (aux : QState (Reg n)) (a : Reg n) :
    (withAux aux).mulVec (Ket a) = TensorState (Ket a) aux := by
  classical
  funext p
  simp only [Matrix.mulVec, dotProduct, withAux, Ket, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, TensorState, ite_mul, one_mul, zero_mul]

/-- The physical Bell circuit with auxiliary preparation has the conjugated effective ket row. -/
theorem prepared_entry {n : ℕ} (aux : QState (Reg n)) (z x a : Reg n) :
    (bellMatrix n * withAux aux) (z, x) a = hadScale n * star (effKet z x aux a) := by
  classical
  calc
    _ = ((bellMatrix n * withAux aux).mulVec (Ket a)) (z, x) := by
      simp only [Matrix.mulVec, dotProduct, Ket, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = ApplyGate (bellMatrix n) (TensorState (Ket a) aux) (z, x) := by
      rw [← Matrix.mulVec_mulVec, with_aux_ket]
      rfl
    _ = _ := by
      rw [← bell_word_apply, bell_word_amplitude]
      simp only [Ket, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The scaled quadratic form of the effective ket gives the ordered Bell probability for mixed input. -/
theorem mixed_bell_diag {n : ℕ} (ρ : Matrix (Reg n) (Reg n) ℂ)
    (aux : QState (Reg n)) (z x : Reg n) :
    let a := bellMatrix n * withAux aux
    (a * ρ * a.conjTranspose) (z, x) (z, x) =
      Complex.ofReal (((2 : ℝ) ^ n)⁻¹) *
        ∑ i, ∑ j, star (effKet z x aux i) * ρ i j * effKet z x aux j := by
  let a := bellMatrix n * withAux aux
  change (a * ρ * a.conjTranspose) (z, x) (z, x) = _
  have hscale : (↑(((2 : ℝ) ^ n)⁻¹) : ℂ) = star (hadScale n) * hadScale n := by
    calc
      _ = (↑(Complex.normSq (hadScale n)) : ℂ) :=
        congrArg Complex.ofReal ((had_scale_norm_sq n).symm.trans
          (Complex.normSq_eq_norm_sq _).symm)
      _ = _ := Complex.normSq_eq_conj_mul_self
  have hentry (i : Reg n) : a (z, x) i = hadScale n * star (effKet z x aux i) :=
    prepared_entry aux z x i
  rw [hscale]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hentry, star_mul, star_star,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Walsh signs multiply when the computational input strings are XORed. -/
theorem walsh_sign_xor {n : ℕ} (z x a : Reg n) :
    walshSign z (xorReg x a) = walshSign z x * walshSign z a := by
  simp only [walshSign, xorReg, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have h (u v w : Bool) :
      (if u && (v ^^ w) then (-1 : ℂ) else 1) =
        (if u && v then (-1 : ℂ) else 1) * (if u && w then (-1 : ℂ) else 1) := by
    cases u <;> cases v <;> cases w <;> simp
  exact h (z i) (x i) (a i)

/-- The global Pauli order sign has squared modulus one. -/
theorem walsh_sign_sq {n : ℕ} (z x : Reg n) : walshSign z x ^ 2 = 1 := by
  simp only [pow_two, walshSign, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  split <;> simp

/-- The source uses the entrywise conjugate of the auxiliary after applying Z then X. -/
noncomputable def sourceKet {n : ℕ} (z x : Reg n) (aux : QState (Reg n)) : QState (Reg n) :=
  fun a => walshSign z (xorReg x a) * star (aux (xorReg x a))

/-- Swapping the two Pauli layers multiplies the effective ket by a real global sign. -/
theorem source_ket_sign {n : ℕ} (z x : Reg n) (aux : QState (Reg n)) (a : Reg n) :
    sourceKet z x aux a = walshSign z x * effKet z x aux a := by
  rw [sourceKet, effKet, walsh_sign_xor, mul_assoc]

/-- The source's Pauli order gives exactly the same quadratic form on every density matrix. -/
theorem source_ket_quadratic {n : ℕ} (z x : Reg n) (aux : QState (Reg n))
    (ρ : Matrix (Reg n) (Reg n) ℂ) :
    (∑ i, ∑ j, star (sourceKet z x aux i) * ρ i j * sourceKet z x aux j) =
      ∑ i, ∑ j, star (effKet z x aux i) * ρ i j * effKet z x aux j := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [source_ket_sign, source_ket_sign, star_mul, walsh_sign_star]
  calc
    _ = (star (effKet z x aux i) * ρ i j * effKet z x aux j) * walshSign z x ^ 2 := by ring
    _ = _ := by rw [walsh_sign_sq, mul_one]

/-- Proposition 4.3 for the actual unitary word and the paper's auxiliary ket convention. -/
theorem source_bell_probability {n : ℕ} (ρ : Matrix (Reg n) (Reg n) ℂ)
    (aux : QState (Reg n)) (z x : Reg n) :
    let a := bellMatrix n * withAux aux
    (a * ρ * a.conjTranspose) (z, x) (z, x) =
      Complex.ofReal (((2 : ℝ) ^ n)⁻¹) *
        ∑ i, ∑ j, star (sourceKet z x aux i) * ρ i j * sourceKet z x aux j := by
  rw [source_ket_quadratic]
  exact mixed_bell_diag ρ aux z x

/-- For a one-qubit input, the adjoint CNOT in Fig. 1 already has dimension four. -/
theorem cnot_pair_dimension :
    Fintype.card (Reg 1 × Reg 1) = 4 := by
  simp [Fintype.card_prod]

/-- Eq. (13)'s printed additional identity would enlarge the one-qubit register pair to dimension eight. -/
theorem extra_identity_dimension :
    Fintype.card ((Reg 1 × Reg 1) × Reg 1) = 8 := by
  simp [Fintype.card_prod]

/-- Adding the pure auxiliary to a mixed input yields the tensor density in Eq. (12). -/
theorem with_aux_density {n : ℕ} (ρ : Matrix (Reg n) (Reg n) ℂ) (aux : QState (Reg n)) :
    withAux aux * ρ * (withAux aux).conjTranspose =
      TensorGate ρ (fun a b => aux a * star (aux b)) := by
  classical
  ext p q
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  change (withAux aux * ρ * (withAux aux).conjTranspose) (i, a) (j, b) =
    ρ i j * (aux a * star (aux b))
  have h (k : Reg n) :
      star (if j = k then aux b else 0) = if j = k then star (aux b) else 0 := by
    by_cases hk : j = k <;> simp [hk]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, withAux, h,
    ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- The two-register Born diagonal of Eq. (12) equals the normalized effective-ket quadratic form. -/
theorem bell_tensor_born {n : ℕ} (ρ : Matrix (Reg n) (Reg n) ℂ)
    (aux : QState (Reg n)) (z x : Reg n) :
    (bellMatrix n * TensorGate ρ (fun a b => aux a * star (aux b)) *
      (bellMatrix n).conjTranspose) (z, x) (z, x) =
        Complex.ofReal (((2 : ℝ) ^ n)⁻¹) *
          ∑ i, ∑ j, star (sourceKet z x aux i) * ρ i j * sourceKet z x aux j := by
  rw [← with_aux_density]
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using source_bell_probability ρ aux z x

/-- The fixed Proposition 4.3 law on the ordered Bell outcomes of the actual circuit. -/
def BellProbabilityLaw : Prop :=
  ∀ (n : ℕ) (ρ : Matrix (Reg n) (Reg n) ℂ) (aux : QState (Reg n)) (z x : Reg n),
    (bellMatrix n * TensorGate ρ (fun a b => aux a * star (aux b)) *
      (bellMatrix n).conjTranspose) (z, x) (z, x) =
        Complex.ofReal (((2 : ℝ) ^ n)⁻¹) *
          ∑ i, ∑ j, star (sourceKet z x aux i) * ρ i j * sourceKet z x aux j

/-- The ordered Born law holds for every width and every independently supplied auxiliary ket. -/
theorem bell_probability_law : BellProbabilityLaw := fun _ => bell_tensor_born

end Qatlib.Papers.StateAuxShad25.BellReadout
end
