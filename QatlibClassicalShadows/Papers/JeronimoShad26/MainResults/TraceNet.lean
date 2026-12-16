/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.JeronimoShad26.MainResults.AppBSupport
public import Qatlib.Concepts.Operator.Norms.SchattenDiamond.DiamondNorm.FiniteDiamondNorm

@[expose] public section

/-!
# Trace-distance stability and finite-net transfer

For [JeronimoShad2026Shadow], Lemma 5.3 and Theorem 5.4, the trace distance is half
the matrix trace norm and the error of a grid estimate is measured in the supremum norm.
Replacing a state by a nearby state changes both the target vector and the probability
of each fixed event under the collective measurement. A uniform guarantee on a given
finite net therefore extends to all density matrices with explicit accuracy and failure
slack. The existence of a measurement satisfying the net guarantee is a separate step.

* [Dimension-Free Polylogarithmic Quantum Shadow Tomography](https://arxiv.org/abs/2608.06345v3)
-/

set_option autoImplicit false

namespace Qatlib.Papers.JeronimoShad26.MainResults.TraceNet

open Matrix
open Qatlib.Papers.JeronimoShad26.MainResults.SourceModel
open Qatlib.Papers.JeronimoShad26.MainResults.AppBSupport
open Qatlib.Concepts.SchattenDiamond.DiamondNorm (diamond_traceNorm_reindex)
open scoped BigOperators ComplexOrder Kronecker MatrixOrder

variable {H J O : Type} [Fintype H] [Fintype J]

/-- Simultaneously relabeling the rows and columns preserves the trace. -/
private theorem trace_relabel (e : H ≃ J) (A : Matrix H H ℂ) :
    (reindex e e A).trace = A.trace :=
  e.symm.sum_comp (fun i => A i i)

variable [DecidableEq H] [DecidableEq J]

/-- A density matrix remains a density matrix after relabeling its basis. -/
private theorem density_relabel (e : H ≃ J) {A : Matrix H H ℂ} (hA : IsDensityOn A) :
    IsDensityOn (reindex e e A) :=
  ⟨hA.1.submatrix e.symm, (trace_relabel e A).trans hA.2⟩

/-- The real trace pairing of positive semidefinite matrices is nonnegative. -/
private theorem born_nonneg {A B : Matrix H H ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ bornOn A B := by
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  unfold bornOn
  rw [hS, star_eq_conjTranspose, ← trace_mul_cycle S B Sᴴ]
  exact (Complex.nonneg_iff.mp (hB.mul_mul_conjTranspose_same S).trace_nonneg).1

/-- Born probabilities are linear in the difference of input matrices. -/
private theorem born_sub_state (E A B : Matrix H H ℂ) :
    bornOn E (A - B) = bornOn E A - bornOn E B := by
  simp [bornOn, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

/-- An effect has expectation at most one on a density matrix. -/
private theorem born_le_one {E A : Matrix H H ℂ} (hE : IsEffectOn E) (hA : IsDensityOn A) :
    bornOn E A ≤ 1 := by
  have h := born_nonneg hE.2 hA.1
  simpa [bornOn, Matrix.sub_mul, Matrix.trace_sub, hA.2] using h

/-- The difference of the expectation of any effect on two density matrices is bounded
by their trace distance, with the factor of one half included in the distance. -/
theorem effect_expectation_sub_le_traceDist {E ρ σ : Matrix H H ℂ}
    (hE : IsEffectOn E) (hρ : IsDensityOn ρ) (hσ : IsDensityOn σ) :
    |bornOn E ρ - bornOn E σ| ≤ traceDistOn ρ σ := by
  classical
  let e := Fintype.equivFin H
  let R := reindex (α := ℂ) e e
  have hRρ := density_relabel e hρ
  have hRσ := density_relabel e hσ
  have hRE : IsEffectOn (R E) := by
    refine ⟨hE.1.submatrix e.symm, ?_⟩
    have h : R (1 - E) = 1 - R E := by
      change reindexAlgEquiv ℂ ℂ e (1 - E) = _
      simp only [map_sub, map_one, coe_reindexAlgEquiv, R]
    rw [← h]
    exact hE.2.submatrix e.symm
  have hborn (A B : Matrix H H ℂ) : bornOn (R A) (R B) = bornOn A B := by
    change (trace (reindexAlgEquiv ℂ ℂ e A * reindexAlgEquiv ℂ ℂ e B)).re = _
    rw [← map_mul]
    exact congrArg Complex.re (trace_relabel e (A * B))
  have hdist : traceDistOn (R ρ) (R σ) = traceDistOn ρ σ := by
    unfold traceDistOn
    change (reindexAlgEquiv ℂ ℂ e ρ - reindexAlgEquiv ℂ ℂ e σ).traceNorm / 2 = _
    rw [← map_sub, coe_reindexAlgEquiv]
    exact congrArg (· / 2) (diamond_traceNorm_reindex e (ρ - σ))
  rw [← hborn E ρ, ← hborn E σ, ← hdist, ← born_sub_state,
    lemma_B_1_trace_variational _ _ hRρ hRσ]
  refine le_csSup ?_ ?_
  · refine ⟨1, ?_⟩
    rintro _ ⟨A, rfl⟩
    change |bornOn A.1 (R ρ - R σ)| ≤ 1
    rw [born_sub_state, abs_sub_le_iff]
    exact ⟨sub_le_self _ (born_nonneg A.2.1 hRσ.1) |>.trans (born_le_one A.2 hRρ),
      sub_le_self _ (born_nonneg A.2.1 hRρ.1) |>.trans (born_le_one A.2 hRσ)⟩
  · exact ⟨⟨R E, hRE⟩, rfl⟩

/-- The positive matrix square root commutes with Kronecker products of positive matrices. -/
private theorem sqrt_kronecker {A : Matrix H H ℂ} {B : Matrix J J ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    CFC.sqrt (A ⊗ₖ B) = CFC.sqrt A ⊗ₖ CFC.sqrt B := by
  apply CFC.sqrt_unique
  · rw [← mul_kronecker_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg,
      CFC.sqrt_mul_sqrt_self B hB.nonneg]
  · exact (PosSemidef.PosSemidef_kronecker
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A))
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B))).nonneg

/-- The trace norm of a Kronecker product is the product of the trace norms. -/
private theorem traceNorm_kronecker (A : Matrix H H ℂ) (B : Matrix J J ℂ) :
    (A ⊗ₖ B).traceNorm = A.traceNorm * B.traceNorm := by
  unfold Matrix.traceNorm
  rw [conjTranspose_kronecker, ← mul_kronecker_mul,
    sqrt_kronecker A.posSemidef_conjTranspose_mul_self B.posSemidef_conjTranspose_mul_self,
    trace_kronecker]
  have him : (trace (CFC.sqrt (Aᴴ * A))).im = 0 :=
    (Complex.nonneg_iff.mp
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))).trace_nonneg).2.symm
  change (_ * _ : ℂ).re = _
  rw [Complex.mul_re, him, zero_mul, sub_zero]
  rfl

/-- Separating the first register from the tail gives an equivalence of copy bases. -/
private def splitRegister (T d : ℕ) : Reg (T + 1) d ≃ Fin d × Reg T d where
  toFun a := (a 0, fun i => a i.succ)
  invFun a := Fin.cons a.1 a.2
  left_inv a := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv a := by simp

/-- Adding the first register is a Kronecker product, up to relabeling the basis. -/
private theorem tensorPower_succ {d : ℕ} (A : Op d) (T : ℕ) :
    tensorPower A (T + 1) =
      reindex (splitRegister T d).symm (splitRegister T d).symm (A ⊗ₖ tensorPower A T) := by
  ext a b
  simp only [tensorPower, of_apply, Fin.prod_univ_succ, reindex_apply, submatrix_apply,
    Equiv.symm_symm, kroneckerMap_apply, splitRegister]
  rfl

/-- Every finite tensor power of a density matrix is again a density matrix. -/
private theorem tensorPower_density {d : ℕ} {A : Op d} (hA : IsDensityOn A) (T : ℕ) :
    IsDensityOn (tensorPower A T) := by
  induction T with
  | zero =>
    have : Unique (Reg 0 d) := ⟨⟨Fin.elim0⟩, fun a => funext fun i => Fin.elim0 i⟩
    have h : tensorPower A 0 = 1 := by
      ext a b
      simp [tensorPower, one_apply, Subsingleton.elim a b]
    rw [h]
    exact ⟨PosSemidef.one, by simp⟩
  | succ T ih =>
    rw [tensorPower_succ]
    exact density_relabel _ ⟨PosSemidef.PosSemidef_kronecker hA.1 ih.1,
      by rw [trace_kronecker, hA.2, ih.2, mul_one]⟩

/-- The trace norm of a density matrix is one. -/
private theorem density_traceNorm {A : Matrix H H ℂ} (hA : IsDensityOn A) :
    A.traceNorm = 1 := by
  simpa [hA.2] using congrArg Complex.re hA.1.traceNorm_eq_trace

/-- The trace distance between two tensor powers grows at most linearly in the copy
count. This is the tensor-power estimate of [JeronimoShad2026Shadow], Lemma 5.3. -/
theorem tensorPower_traceDist_le {d : ℕ} {ρ σ : Op d}
    (hρ : IsDensityOn ρ) (hσ : IsDensityOn σ) (T : ℕ) :
    traceDistOn (tensorPower ρ T) (tensorPower σ T) ≤ T * traceDistOn ρ σ := by
  induction T with
  | zero => simp [traceDistOn, tensorPower, Matrix.traceNorm_zero]
  | succ T ih =>
    let e := (splitRegister T d).symm
    let A := tensorPower ρ T
    let B := tensorPower σ T
    have hdiff : (ρ ⊗ₖ A) - (σ ⊗ₖ B) = (ρ - σ) ⊗ₖ A + σ ⊗ₖ (A - B) := by
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply]
      ring
    have hstep : ((ρ ⊗ₖ A) - (σ ⊗ₖ B)).traceNorm ≤
        (ρ - σ).traceNorm + (A - B).traceNorm := by
      rw [hdiff]
      refine (Matrix.traceNorm_add_le _ _).trans_eq ?_
      rw [traceNorm_kronecker, traceNorm_kronecker, density_traceNorm (tensorPower_density hρ T),
        density_traceNorm hσ, mul_one, one_mul]
    rw [tensorPower_succ ρ, tensorPower_succ σ, traceDistOn]
    change (reindexAlgEquiv ℂ ℂ e (ρ ⊗ₖ A) -
      reindexAlgEquiv ℂ ℂ e (σ ⊗ₖ B)).traceNorm / 2 ≤ _
    rw [← map_sub, coe_reindexAlgEquiv, diamond_traceNorm_reindex, Nat.cast_succ, add_mul]
    unfold traceDistOn at ih ⊢
    change (A - B).traceNorm / 2 ≤ (T : ℝ) * ((ρ - σ).traceNorm / 2) at ih
    linarith

/-- Summing the effects of the outcomes in an event gives a single effect. -/
private theorem event_isEffect [Fintype O] (N : Povm O H) (S : Finset O) :
    IsEffectOn (∑ o ∈ S, N.effect o) := by
  classical
  refine ⟨Matrix.posSemidef_sum S (fun o _ => N.effect_pos o), ?_⟩
  rw [← N.effect_total, ← Finset.sum_compl_add_sum S, add_sub_cancel_right]
  exact Matrix.posSemidef_sum _ (fun o _ => N.effect_pos o)

/-- The difference in probability of any fixed collective POVM event on two tensor
powers is bounded by the number of copies times their single-copy trace distance. -/
theorem collective_event_sub_le [Fintype O] {d T : ℕ}
    (N : Povm O (Reg T d)) (S : Finset O) {ρ σ : Op d}
    (hρ : IsDensityOn ρ) (hσ : IsDensityOn σ) :
    |(∑ o ∈ S, bornOn (N.effect o) (tensorPower ρ T)) -
      (∑ o ∈ S, bornOn (N.effect o) (tensorPower σ T))| ≤ T * traceDistOn ρ σ := by
  have hsum (A : Matrix (Reg T d) (Reg T d) ℂ) :
      bornOn (∑ o ∈ S, N.effect o) A = ∑ o ∈ S, bornOn (N.effect o) A := by
    simp [bornOn, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  rw [← hsum, ← hsum]
  exact (effect_expectation_sub_le_traceDist (event_isEffect N S)
    (tensorPower_density hρ T) (tensorPower_density hσ T)).trans
      (tensorPower_traceDist_le hρ hσ T)

/-- If a fixed grid POVM succeeds on a finite trace-distance net, it succeeds on every
density matrix with accuracy slack at least the radius and failure slack at least
the copy count times the radius. This is [JeronimoShad2026Shadow], Theorem 5.4. -/
theorem grid_failure_le_of_trace_net {M d T K : ℕ}
    (N : Povm (Fin M → Fin (K + 1)) (Reg T d)) (E : Fin M → Op d)
    (hE : ∀ j, IsEffectOn (E j)) {ε εnet β δ s : ℝ}
    (hε : εnet + s ≤ ε) (hβ : β + T * s ≤ δ)
    (F : Finset (Op d)) (hF : ∀ σ ∈ F, IsDensityOn σ)
    (hnet : ∀ ρ, IsDensityOn ρ → ∃ σ ∈ F, traceDistOn ρ σ ≤ s)
    (hbound : ∀ σ ∈ F, gridFailMass N E σ εnet ≤ β)
    (ρ : Op d) (hρ : IsDensityOn ρ) : gridFailMass N E ρ ε ≤ δ := by
  classical
  obtain ⟨σ, hσF, hs⟩ := hnet ρ hρ
  have hσ := hF σ hσF
  let error (A : Op d) (z : Fin M → Fin (K + 1)) :=
    linfNorm (fun j => |gridVec M K z j - bornOn (E j) A|)
  let bad (A : Op d) (t : ℝ) := Finset.univ.filter (fun z => t < error A z)
  have hbad : bad ρ ε ⊆ bad σ εnet := by
    intro z hz
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    contrapose! hz
    by_cases hM : 0 < M
    · let _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
      simp only [error, linfNorm, dite_eq_left hM, abs_abs] at hz ⊢
      refine Finset.sup'_le _ _ (fun j hj => ?_)
      have hjσ := (Finset.le_sup' (fun j => |gridVec M K z j - bornOn (E j) σ|) hj).trans hz
      have hjρ := (effect_expectation_sub_le_traceDist (hE j) hρ hσ).trans hs
      calc
        |gridVec M K z j - bornOn (E j) ρ| ≤
            |gridVec M K z j - bornOn (E j) σ| + |bornOn (E j) ρ - bornOn (E j) σ| := by
          simpa only [abs_sub_comm (bornOn (E j) σ) (bornOn (E j) ρ)] using
            abs_sub_le (gridVec M K z j) (bornOn (E j) σ) (bornOn (E j) ρ)
        _ ≤ ε := (add_le_add hjσ hjρ).trans hε
    · simp only [error, linfNorm, dite_eq_right hM] at hz ⊢
      have hdist : 0 ≤ traceDistOn ρ σ := div_nonneg (Matrix.traceNorm_nonneg _) (by norm_num)
      linarith
  have hmass (A : Op d) (t : ℝ) :
      gridFailMass N E A t = ∑ z ∈ bad A t, bornOn (N.effect z) (tensorPower A T) := by
    rw [Finset.sum_filter]
    rfl
  have hevent := abs_le.mp (collective_event_sub_le N (bad σ εnet) hρ hσ)
  have hscaled := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) T)
  calc
    gridFailMass N E ρ ε = _ := hmass ρ ε
    _ ≤ ∑ z ∈ bad σ εnet, bornOn (N.effect z) (tensorPower ρ T) :=
      Finset.sum_le_sum_of_subset_of_nonneg hbad
        (fun z _ _ => born_nonneg (N.effect_pos z) (tensorPower_density hρ T).1)
    _ ≤ gridFailMass N E σ εnet + T * s := by rw [hmass]; linarith [hevent.2]
    _ ≤ δ := by linarith [hbound σ hσF]

end Qatlib.Papers.JeronimoShad26.MainResults.TraceNet
