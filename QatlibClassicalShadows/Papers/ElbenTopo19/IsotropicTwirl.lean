/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibClassicalShadows.Papers.ElbenTopo19.MainResults.ConjugateTwirl
public import QatlibClassicalShadows.Papers.ElbenRandMeas19.UnitaryDesignsAndTwirls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Unitary and Isotropic Twirling Channels for Many-Body Topological Invariants

Formalizes [ElbenTopo19] (`1906.05011v1`), Appendix A.1 Eqs. (A1)–(A4) and Eq. (A7) (`c009`),
together with the 2-design closure properties, single-qubit Pauli operators, and site-factorized
mixed two-copy twirling channel used by all four MBTI protocols in `TopologicalInvariants.lean`:

1. **Whole-observable unitary and isotropic twirls (Eqs. (A1)–(A2))**:
   - Exact qubit Weingarten formula (A1) for any finite unitary 2-design `(μ, U)` on `Fin 2`.
   - Generic isotropic twirl `Ψ(O) = ∑_s μ(s) (U_s† ⊗ (U_s*)†) O (U_s ⊗ U_s*)` and the exact
     partial-transpose identity `Ψ(O) = [Φ(O^{T₂})]^{T₂}` (Eq. (A2)) for all operators `O` and
     all unitary ensembles.
2. **Diagonal score `Õ`, swap `𝕊`, equal-symbol operator `𝕋`, and finite-moment closure (Eqs. (A3)–(A4), (A7))**:
   - `diagQubitKernel = 2 ∑_{s,s'} (-2)^{-D[s,s']} |s,s'⟩⟨s,s'| = diagLocalKernelOp 2`.
   - `Φ(Õ) = 𝕊` (Eq. (A3)) and `Ψ(Õ) = 𝕊^{T₂} = ∑_{s,s'} |s,s⟩⟨s',s'| = 𝕋` (Eq. (A4)) for any
     unitary 2-design, bridging directly to preserved `ConjugateTwirl.conjugatePairTwirl` and
     discharging its `HasProjectiveMoment` obligation both abstractly and via the concrete
     24-element single-qubit Clifford 2-design (`clifford1Dist`, `clifford1Op`).
3. **2-design invariance & single-qubit Pauli matrices**:
   - Closure of `IsUnitary2Design` under entrywise conjugation (`conjugateSetting`) and right
     unitary multiplication (`U · V`), plus concrete `pauliX`, `pauliY`, `pauliZ` with
     `pauliYᵀ = -pauliY` and diagonal computational-basis readout for `pauliZ`.
4. **General site-wise mixed two-copy twirl factorization**:
   - Site-by-site factorization of `mixedLocalTwirl2 μ U₁ U₂ (productTwoCopy O)` for arbitrary
     pairings `(U₁, U₂)` (matched, conjugated, Pauli-inserted, or identity).
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Kronecker Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Foundations.PPTMatrix.OperatorCones
open Qatlib.Papers.ElbenRandMeas19.MainResults.LocalKernel
open Qatlib.Papers.ElbenTopo19.MainResults
open QatlibClassicalShadows.Papers.BrickShad23.PauliFrame
open QatlibClassicalShadows.Papers.BrickShad23.GeneralSupportFrame
open QatlibClassicalShadows.Papers.ElbenRandMeas19.UnitaryDesignsAndTwirls

namespace QatlibClassicalShadows.Papers.ElbenTopo19.IsotropicTwirl

/-! ## Section 1: Whole-Observable Unitary and Isotropic Twirling Channels (Eqs. (A1)–(A2)) -/

/-- Exact qubit (`d = 2`) unitary 2-fold twirling channel formula of Appendix A.1 Eq. (A1):
`Φ(O) = (1/3) (Tr[O] - (1/2) Tr[𝕊 O]) 1 + (1/3) (Tr[𝕊 O] - (1/2) Tr[O]) 𝕊`,
valid for any finite unitary 2-design `(μ, U)` on `Fin 2` and any two-qubit operator `O`. -/
theorem unitary2Design_backTwirl2_qubit {S : Type} [Fintype S]
    (μ : FinDist S) (U : S → Operator 2) (h2 : IsUnitary2Design μ U)
    (O : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    backTwirl2 μ U O =
      ((1 / 3 : ℂ) * (O.trace - (1 / 2 : ℂ) * (swapOp (Fin 2) * O).trace)) •
        (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
      ((1 / 3 : ℂ) * ((swapOp (Fin 2) * O).trace - (1 / 2 : ℂ) * O.trace)) •
        swapOp (Fin 2) := by
  rw [unitary2Design_backTwirl2 μ U h2 O]
  unfold haarTwirl2
  have hst : swapTrace O = (swapOp (Fin 2) * O).trace := by
    unfold swapTrace
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, swapOp, Matrix.of_apply]
    have hdiag (x : Fin 2 × Fin 2) :
        (∑ y : Fin 2 × Fin 2, (if x.swap = y then (1 : ℂ) else 0) * O y x) = O x.swap x := by
      rw [Finset.sum_eq_single x.swap]
      · simp
      · intro y _ hy; simp [hy.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hdiag]
    exact Fintype.sum_equiv (Equiv.prodComm (Fin 2) (Fin 2)) _ _ fun ⟨_, _⟩ => rfl
  rw [hst, Fintype.card_fin]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_ofNat]
  ring

/-- Generic two-copy twirl with possibly distinct local unitaries `U₁`, `U₂` in the two arms:
`∑_s μ(s) (U₁(s)† ⊗ U₂(s)†) O (U₁(s) ⊗ U₂(s))`. -/
def siteTwoCopyTwirl {S : Type} [Fintype S] {d : ℕ}
    (μ : FinDist S) (U₁ U₂ : S → Operator d)
    (O : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ∑ s : S, (μ.prob s : ℂ) • (((U₁ s)ᴴ ⊗ₖ (U₂ s)ᴴ) * O * (U₁ s ⊗ₖ U₂ s))

/-- Isotropic twirling channel of Appendix A.1 Eq. (A2):
`Ψ(O) = ∑_s μ(s) (U_s† ⊗ (U_s*)†) O (U_s ⊗ U_s*)`. -/
def isotropicTwirl {S : Type} [Fintype S] {d : ℕ}
    (μ : FinDist S) (U : S → Operator d)
    (O : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  siteTwoCopyTwirl μ U (fun s => conjugateSetting (U s)) O

/-- Second partial transpose `T₂` is an involution. -/
theorem partialTranspose_involutive {d e : ℕ}
    (A : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ) :
    PartialTranspose (PartialTranspose A) = A := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rfl

/-- Second partial transpose commutes with sums. -/
theorem partialTranspose_sum {ι : Type*} {d e : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ) :
    PartialTranspose (∑ i ∈ s, f i) = ∑ i ∈ s, PartialTranspose (f i) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [PartialTranspose, Matrix.sum_apply]

/-- Second partial transpose commutes with scalar multiplication. -/
theorem partialTranspose_smul {d e : ℕ} (c : ℂ)
    (A : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ) :
    PartialTranspose (c • A) = c • PartialTranspose A := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [PartialTranspose]

/-- Second partial transpose commutes with addition. -/
theorem partialTranspose_add {d e : ℕ}
    (A B : Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ) :
    PartialTranspose (A + B) = PartialTranspose A + PartialTranspose B := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [PartialTranspose]

/-- Second partial transpose acts on Kronecker products as `A ⊗ Bᵀ`. -/
theorem partialTranspose_kron {d e : ℕ} (A : Operator d) (B : Operator e) :
    PartialTranspose (A ⊗ₖ B) = A ⊗ₖ Bᵀ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [PartialTranspose, Matrix.kroneckerMap_apply, Matrix.transpose_apply]

/-- Single-unitary partial-transpose conjugation identity underlying Appendix A.1 Eq. (A2):
`(U† ⊗ (U*)†) O (U ⊗ U*) = [(U† ⊗ U†) O^{T₂} (U ⊗ U)]^{T₂}` for any matrix `U` and operator `O`. -/
theorem conj_isotropic_eq_partialTranspose {d : ℕ} (U : Operator d)
    (O : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    ((Uᴴ ⊗ₖ (conjugateSetting U)ᴴ) * O * (U ⊗ₖ conjugateSetting U)) =
      PartialTranspose (((Uᴴ ⊗ₖ Uᴴ) * PartialTranspose O * (U ⊗ₖ U))) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, PartialTranspose, Matrix.of_apply,
    conjugateSetting, Matrix.transpose_apply, Matrix.conjTranspose_apply, star_star]
  simp_rw [Finset.sum_mul]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let sw : ((Fin d × Fin d) × (Fin d × Fin d)) ≃ ((Fin d × Fin d) × (Fin d × Fin d)) :=
    { toFun := fun ⟨⟨c, f⟩, ⟨a, b⟩⟩ => ((c, b), (a, f))
      invFun := fun ⟨⟨c, b⟩, ⟨a, f⟩⟩ => ((c, f), (a, b))
      left_inv := by rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
      right_inv := by rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl }
  refine Fintype.sum_equiv sw _ _ fun ⟨⟨c, f⟩, ⟨a, b⟩⟩ => ?_
  simp only [sw, Equiv.coe_fn_mk]
  ring

/-- Appendix A.1 Eq. (A2): for any finite ensemble `(μ, U)` and any two-qudit operator `O`,
the isotropic twirling channel equals the second partial transpose of the unitary twirl of `O^{T₂}`:
`Ψ(O) = [Φ(O^{T₂})]^{T₂}`. -/
theorem isotropicTwirl_eq_partialTranspose_backTwirl2 {S : Type} [Fintype S] {d : ℕ}
    (μ : FinDist S) (U : S → Operator d)
    (O : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    isotropicTwirl μ U O = PartialTranspose (backTwirl2 μ U (PartialTranspose O)) := by
  unfold isotropicTwirl siteTwoCopyTwirl backTwirl2
  rw [partialTranspose_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [partialTranspose_smul, conj_isotropic_eq_partialTranspose]

/-- Whole-observable isotropic twirling channel for any finite unitary 2-design `(μ, U)` and any
operator `O` on `Fin d × Fin d` (Appendix A.1 Eq. (A2) composed with Eq. (A1)). -/
theorem isotropicTwirl_2design {S : Type} [Fintype S] {d : ℕ}
    (μ : FinDist S) (U : S → Operator d) (h2 : IsUnitary2Design μ U)
    (O : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    isotropicTwirl μ U O = PartialTranspose (haarTwirl2 (PartialTranspose O)) := by
  rw [isotropicTwirl_eq_partialTranspose_backTwirl2, unitary2Design_backTwirl2 μ U h2]

/-! ## Section 2: Diagonal Score `Õ`, Equal-Symbol Operator `𝕋`, Eqs. (A3)–(A4), and Moments -/

/-- The unnormalized equal-symbol operator `𝕋 = ∑_{s, s'} |s, s⟩⟨s', s'|` of Appendix A.1 Eq. (A4). -/
def equalSymbolOp (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun ⟨a, b⟩ ⟨c, e⟩ => if a = b ∧ c = e then 1 else 0

/-- Matrix-entry identity `𝕊^{T₂} = 𝕋` of Appendix A.1 Eq. (A4). -/
theorem partialTranspose_swapOp_eq_equalSymbolOp (d : ℕ) :
    PartialTranspose (swapOp (Fin d)) = equalSymbolOp d := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [PartialTranspose, Matrix.of_apply, swapOp, equalSymbolOp, Prod.swap_prod_mk,
    Prod.mk.injEq]
  by_cases h : a = b ∧ c = e
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬(e = c ∧ a = b) := fun ⟨h1, h2⟩ => h ⟨h2, h1.symm⟩
    rw [ite_eq_right h', ite_eq_right h]

/-- Explicit outer-product expansion `𝕋 = ∑_{s, s'} |s, s⟩⟨s', s'|` of Appendix A.1 Eq. (A4). -/
theorem equalSymbolOp_eq_sum (d : ℕ) :
    equalSymbolOp d =
      ∑ s : Fin d, ∑ s' : Fin d,
        Matrix.of fun (x y : Fin d × Fin d) =>
          if x = (s, s) ∧ y = (s', s') then (1 : ℂ) else 0 := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [equalSymbolOp, Matrix.of_apply, Matrix.sum_apply, Prod.mk.injEq]
  by_cases h : a = b ∧ c = e
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro s' _ hs'; simp [hs'.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro s _ hs
      refine Finset.sum_eq_zero fun s' _ => ?_
      simp [hs.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [ite_eq_right h]
    refine (Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun s' _ => ?_).symm
    rw [ite_eq_right]
    rintro ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact h ⟨rfl, rfl⟩

/-- The qubit diagonal operator `Õ = 2 ∑_{s, s'} (-2)^{-D[s, s']} |s, s'⟩⟨s, s'|` of Appendix A.1
(p. 5) and Eq. (A7) (p. 6). -/
def diagQubitKernel : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (2 : ℂ) • ∑ s : Fin 2, ∑ s' : Fin 2,
    ((-(2 : ℂ)) ^ (-(if s = s' then (0 : ℤ) else 1))) •
      (Projector ({s} : Finset (Fin 2)) ⊗ₖ Projector ({s'} : Finset (Fin 2)))

/-- `Õ` coincides with the `d = 2` diagonal local swap kernel (`2` on matches, `-1` on mismatches). -/
theorem diagQubitKernel_eq_diagLocalKernelOp :
    diagQubitKernel = diagLocalKernelOp 2 := by
  unfold diagQubitKernel diagLocalKernelOp
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [smul_smul]
  congr 1
  by_cases h : s = s'
  · subst h; simp [symbolScore]
  · simp only [h, ↓reduceIte, symbolScore]
    norm_num

/-- Diagonal computational-basis kernels are invariant under second partial transpose `T₂`. -/
theorem partialTranspose_diagLocalKernelOp (d : ℕ) :
    PartialTranspose (diagLocalKernelOp d) = diagLocalKernelOp d := by
  unfold diagLocalKernelOp
  rw [partialTranspose_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [partialTranspose_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [partialTranspose_smul, partialTranspose_kron]
  have htr : (Projector ({c} : Finset (Fin d)))ᵀ = Projector ({c} : Finset (Fin d)) := by
    unfold Projector
    exact Matrix.diagonal_transpose _
  rw [htr]

/-- Appendix A.1 Eq. (A3): under any single-qubit unitary 2-design `(μ, U)`, `Φ(Õ) = 𝕊`. -/
theorem twirl_diagQubitKernel_eq_swap {S : Type} [Fintype S]
    (μ : FinDist S) (U : S → Operator 2) (h2 : IsUnitary2Design μ U) :
    backTwirl2 μ U diagQubitKernel = swapOp (Fin 2) := by
  rw [diagQubitKernel_eq_diagLocalKernelOp]
  exact diagLocalKernelOp_twirl_eq_swap (by norm_num) μ U h2

/-- General-dimension (`d ≥ 2`) Appendix A.1 Eq. (A4): under any finite unitary 2-design `(μ, U)`,
`Ψ(diagLocalKernelOp d) = 𝕊^{T₂} = 𝕋`. -/
theorem isotropicTwirl_diagLocalKernelOp_eq_equalSymbolOp {S : Type} [Fintype S] {d : ℕ}
    (hd : 2 ≤ d) (μ : FinDist S) (U : S → Operator d) (h2 : IsUnitary2Design μ U) :
    isotropicTwirl μ U (diagLocalKernelOp d) = equalSymbolOp d := by
  rw [isotropicTwirl_eq_partialTranspose_backTwirl2, partialTranspose_diagLocalKernelOp,
    diagLocalKernelOp_twirl_eq_swap hd μ U h2, partialTranspose_swapOp_eq_equalSymbolOp]

/-- Appendix A.1 Eq. (A4) for qubits: under any single-qubit unitary 2-design `(μ, U)`,
`Ψ(Õ) = 𝕊^{T₂} = 𝕋`. -/
theorem isotropicTwirl_diagQubitKernel_eq_equalSymbolOp {S : Type} [Fintype S]
    (μ : FinDist S) (U : S → Operator 2) (h2 : IsUnitary2Design μ U) :
    isotropicTwirl μ U diagQubitKernel = equalSymbolOp 2 := by
  rw [diagQubitKernel_eq_diagLocalKernelOp]
  exact isotropicTwirl_diagLocalKernelOp_eq_equalSymbolOp (by norm_num) μ U h2

/-- Exact bridge to the preserved upstream `ConjugateTwirl.conjugatePairTwirl`:
`conjugatePairTwirl μ U = isotropicTwirl μ U (diagLocalKernelOp d)`. -/
theorem conjugatePairTwirl_eq_isotropicTwirl_diag {S : Type} [Fintype S] {d : ℕ}
    (μ : FinDist S) (U : S → Operator d) :
    conjugatePairTwirl μ U = isotropicTwirl μ U (diagLocalKernelOp d) := by
  unfold conjugatePairTwirl isotropicTwirl siteTwoCopyTwirl diagLocalKernelOp
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1
  have hTG (A B : Operator d) : TensorGate A B = A ⊗ₖ B := by
    ext ⟨i, k⟩ ⟨j, l⟩; simp [tensorGate_apply, Matrix.kroneckerMap_apply]
  rw [hTG, ensembleProjector, ensembleProjector, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]

/-- Driving preserved `ConjugateTwirl.conjugate_pair_twirl_eq_partial_transpose` directly from
`IsUnitary2Design`, discharging its `HasProjectiveMoment` finite-moment obligation. -/
theorem conjugatePairTwirl_of_unitary2Design {S : Type} [Fintype S] {d : ℕ}
    (hd : 2 ≤ d) (μ : FinDist S) (U : S → Operator d) (h2 : IsUnitary2Design μ U) :
    conjugatePairTwirl μ U =
      PartialTranspose (permMatrix Prod.swap : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :=
  conjugate_pair_twirl_eq_partial_transpose (by omega) μ U
    (fun s => unitary_mem_unitaryGroup (U s) (h2.1 s))
    (unitary2Design_hasProjectiveMoment hd μ U h2)

/-- Concrete, assumption-free 24-element single-qubit Clifford witness for both Appendix A.1
Eq. (A3) (`Φ(Õ) = 𝕊`) and Eq. (A4) (`Ψ(Õ) = 𝕋`). -/
theorem clifford1_eq_A3_A4 :
    backTwirl2 clifford1Dist clifford1Op diagQubitKernel = swapOp (Fin 2) ∧
      isotropicTwirl clifford1Dist clifford1Op diagQubitKernel = equalSymbolOp 2 :=
  ⟨twirl_diagQubitKernel_eq_swap clifford1Dist clifford1Op clifford1_isUnitary2Design,
    isotropicTwirl_diagQubitKernel_eq_equalSymbolOp clifford1Dist clifford1Op
      clifford1_isUnitary2Design⟩

/-! ## Section 3: 2-Design Closure Properties and Single-Qubit Pauli Operators -/

private theorem swapOp_conj_entry {d : ℕ} (x y : Fin d × Fin d) :
    (starRingEnd ℂ) (swapOp (Fin d) x y) = swapOp (Fin d) x y := by
  simp only [swapOp, Matrix.of_apply]
  split_ifs <;> simp

private theorem one_conj_entry {d : ℕ} (x y : Fin d × Fin d) :
    (starRingEnd ℂ) ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) x y) =
      (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) x y := by
  simp only [Matrix.one_apply]
  split_ifs <;> simp

/-- Entrywise complex conjugation preserves `IsUnitary2Design`: if `(μ, U)` is a unitary 2-design
on `Fin d`, then so is `(μ, fun s => conjugateSetting (U s))`. -/
theorem unitary2Design_conjugateSetting {S : Type} [Fintype S] {d : ℕ}
    (μ : FinDist S) (U : S → Operator d) (h2 : IsUnitary2Design μ U) :
    IsUnitary2Design μ (fun s => conjugateSetting (U s)) := by
  refine ⟨fun s => ?_, fun O => ?_⟩
  · have hU := unitary_mem_unitaryGroup (U s) (h2.1 s)
    have hUc := conjugate_setting_unitary (U s) hU
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hUc
  · let Obar : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := Matrix.of fun x y => star (O x y)
    have hO := h2.2 Obar
    have htr : Obar.trace = star O.trace := by
      simp only [Matrix.trace, Matrix.diag, Obar, Matrix.of_apply, Complex.star_def, map_sum]
    have hst : swapTrace Obar = star (swapTrace O) := by
      simp only [swapTrace, Obar, Matrix.of_apply, Complex.star_def, map_sum]
    ext x y
    have hpt := congrArg (fun M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ => star (M x y)) hO
    have hLHS : star (twirl2 μ U Obar x y) =
        twirl2 μ (fun s => conjugateSetting (U s)) O x y := by
      unfold twirl2
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.star_def, map_sum,
        map_mul, Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
        conjugateSetting, Matrix.transpose_apply, Obar, Matrix.of_apply,
        Complex.star_def, map_sum, map_mul, starRingEnd_self_apply]
    have hRHS : star (haarTwirl2 Obar x y) = haarTwirl2 O x y := by
      unfold haarTwirl2
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, htr, hst,
        Complex.star_def, map_add, map_mul, map_div₀, map_sub, map_pow, map_natCast, map_one,
        starRingEnd_self_apply, one_conj_entry, swapOp_conj_entry]
    rw [← hLHS, hpt, hRHS]

/-- Right multiplication by a fixed unitary preserves `IsUnitary2Design`: if `(μ, U)` is a unitary
2-design on `Fin d` and `V` is unitary, then `(μ, fun s => U s * V)` is a unitary 2-design. -/
theorem unitary2Design_rightMul {S : Type} [Fintype S] {d : ℕ}
    (μ : FinDist S) (U : S → Operator d) (h2 : IsUnitary2Design μ U)
    (V : Operator d) (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    IsUnitary2Design μ (fun s => U s * V) := by
  have hV1 : V * Vᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV
  have hV2 : Vᴴ * V = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  refine ⟨fun s => ?_, fun O => ?_⟩
  · calc (U s * V)ᴴ * (U s * V)
        = Vᴴ * ((U s)ᴴ * U s) * V := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Vᴴ * 1 * V := by rw [h2.1 s]
      _ = 1 := by rw [Matrix.mul_one, hV2]
  · let O' : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := (V ⊗ₖ V) * O * (Vᴴ ⊗ₖ Vᴴ)
    have htw : twirl2 μ (fun s => U s * V) O = twirl2 μ U O' := by
      unfold twirl2
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      have hL : (U s * V) ⊗ₖ (U s * V) = (U s ⊗ₖ U s) * (V ⊗ₖ V) :=
        Matrix.mul_kronecker_mul (U s) V (U s) V
      have hR : ((U s * V) ⊗ₖ (U s * V))ᴴ = (Vᴴ ⊗ₖ Vᴴ) * (U s ⊗ₖ U s)ᴴ := by
        rw [hL, Matrix.conjTranspose_mul]
        congr 1
        ext ⟨a, b⟩ ⟨c, e⟩
        simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
      rw [hR, hL]
      simp only [O', Matrix.mul_assoc]
    rw [htw, h2.2 O']
    have htr : O'.trace = O.trace := by
      unfold O'
      rw [Matrix.trace_mul_cycle, ← Matrix.mul_kronecker_mul, hV2, Matrix.one_kronecker_one,
        Matrix.one_mul]
    have hcomm : swapOp (Fin d) * (V ⊗ₖ V) = (V ⊗ₖ V) * swapOp (Fin d) := by
      ext ⟨a, b⟩ ⟨c, e⟩
      simp only [Matrix.mul_apply, swapOp, Matrix.of_apply, Matrix.kroneckerMap_apply]
      rw [Finset.sum_eq_single (b, a)]
      · rw [Finset.sum_eq_single (e, c)]
        · simp [mul_comm]
        · intro z _ hz
          have hne : z.swap ≠ (c, e) := fun h => hz (by rw [← Prod.swap_swap z, h]; rfl)
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro z _ hz; simp [hz.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hst : swapTrace O' = swapTrace O := by
      have hst_eq (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
          swapTrace A = (swapOp (Fin d) * A).trace := by
        unfold swapTrace
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, swapOp, Matrix.of_apply]
        have hdiag (x : Fin d × Fin d) :
            (∑ y : Fin d × Fin d, (if x.swap = y then (1 : ℂ) else 0) * A y x) = A x.swap x := by
          rw [Finset.sum_eq_single x.swap]
          · simp
          · intro y _ hy; simp [hy.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [hdiag]
        exact Fintype.sum_equiv (Equiv.prodComm (Fin d) (Fin d)) _ _ fun ⟨_, _⟩ => rfl
      rw [hst_eq, hst_eq]
      unfold O'
      calc (swapOp (Fin d) * ((V ⊗ₖ V) * O * (Vᴴ ⊗ₖ Vᴴ))).trace
          = ((swapOp (Fin d) * (V ⊗ₖ V)) * O * (Vᴴ ⊗ₖ Vᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = (((V ⊗ₖ V) * swapOp (Fin d)) * O * (Vᴴ ⊗ₖ Vᴴ)).trace := by rw [hcomm]
        _ = ((Vᴴ ⊗ₖ Vᴴ) * ((V ⊗ₖ V) * (swapOp (Fin d) * O))).trace := by
              rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = (((Vᴴ ⊗ₖ Vᴴ) * (V ⊗ₖ V)) * (swapOp (Fin d) * O)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (swapOp (Fin d) * O).trace := by
              rw [← Matrix.mul_kronecker_mul, hV2, Matrix.one_kronecker_one, Matrix.one_mul]
    unfold haarTwirl2
    rw [htr, hst]

/-- Single-qubit Pauli-X operator `σ_x` on `Fin 2`. -/
def pauliX : Operator 2 := !![0, 1; 1, 0]

/-- Single-qubit Pauli-Y operator `σ_y` on `Fin 2`. -/
def pauliY : Operator 2 := !![0, -Complex.I; Complex.I, 0]

/-- Single-qubit Pauli-Z operator `σ_z` on `Fin 2`. -/
def pauliZ : Operator 2 := !![1, 0; 0, -1]

theorem pauliX_herm : pauliXᴴ = pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]

theorem pauliX_sq : pauliX * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliX_mem_unitaryGroup : pauliX ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [Matrix.star_eq_conjTranspose, pauliX_herm, pauliX_sq]

theorem pauliY_herm : pauliYᴴ = pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY]

theorem pauliY_sq : pauliY * pauliY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliY_mem_unitaryGroup : pauliY ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [Matrix.star_eq_conjTranspose, pauliY_herm, pauliY_sq]

/-- Key time-reversal transpose identity: `σ_yᵀ = -σ_y` (causing the `(-1)^n` factors on
`(u_T ρ u_T†)^{T₁} = u_T ρ^{T₁} u_T†` to cancel identically for every `n`). -/
theorem pauliY_transpose : pauliYᵀ = -pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY]

theorem pauliZ_herm : pauliZᴴ = pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]

theorem pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliZ_mem_unitaryGroup : pauliZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [Matrix.star_eq_conjTranspose, pauliZ_herm, pauliZ_sq]

/-- Signed Pauli-Z computational-basis readout eigenvalue `⟨s | σ_z | s⟩ ∈ {+1, -1}`
(Appendix B, p. 7). -/
def pauliZSign (s : Fin 2) : ℝ := if s = 0 then 1 else -1

/-- `pauliZ` is diagonal in the computational basis with diagonal entries `pauliZSign s`. -/
theorem pauliZ_eq_sum_projectors :
    pauliZ = ∑ s : Fin 2, (pauliZSign s : ℂ) • Projector ({s} : Finset (Fin 2)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliZSign, Projector, Fin.sum_univ_two]

/-- The two-copy operator `σ_z ⊗ σ_z` equals the diagonal signed readout operator
`∑_{s, s'} ⟨s|σ_z|s⟩ ⟨s'|σ_z|s'⟩ |s⟩⟨s| ⊗ |s'⟩⟨s'|` of Appendix B (p. 7). -/
theorem pauliZ_kron_pauliZ_eq_diag :
    pauliZ ⊗ₖ pauliZ =
      ∑ s : Fin 2, ∑ s' : Fin 2,
        ((pauliZSign s : ℂ) * (pauliZSign s' : ℂ)) •
          (Projector ({s} : Finset (Fin 2)) ⊗ₖ Projector ({s'} : Finset (Fin 2))) := by
  rw [pauliZ_eq_sum_projectors]
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  ring

/-! ## Section 4: General Site-Wise Mixed Two-Copy Twirl Factorization -/

/-- Independent local two-copy twirling channel on `I` sites where arm 1 applies `U₁ i (u i)` and
arm 2 applies `U₂ i (u i)` (covering matched settings `U₂ = U₁`, conjugated settings
`U₂ = conjugateSetting ∘ U₁`, Pauli-inserted settings, and identity settings simultaneously). -/
def mixedLocalTwirl2 {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] {d : ℕ}
    (μ : I → FinDist S) (U₁ U₂ : I → S → Operator d)
    (O : Matrix ((I → Fin d) × (I → Fin d)) ((I → Fin d) × (I → Fin d)) ℂ) :
    Matrix ((I → Fin d) × (I → Fin d)) ((I → Fin d) × (I → Fin d)) ℂ :=
  ∑ u : I → S, (∏ i : I, ((μ i).prob (u i) : ℂ)) •
    (((productOperator (fun i => (U₁ i (u i))ᴴ)) ⊗ₖ (productOperator (fun i => (U₂ i (u i))ᴴ))) *
      O *
      ((productOperator (fun i => U₁ i (u i))) ⊗ₖ (productOperator (fun i => U₂ i (u i)))))

/-- General site-by-site tensor factorization for any independent local mixed two-copy twirling
channel `mixedLocalTwirl2` acting on a tensor product of two-copy site operators
`productTwoCopy O` (Appendices A.3, B.1, B.2). -/
theorem mixedLocalTwirl2_tensor_factorizes {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    {d : ℕ} (μ : I → FinDist S) (U₁ U₂ : I → S → Operator d)
    (O : I → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    mixedLocalTwirl2 μ U₁ U₂ (productTwoCopy O) =
      productTwoCopy (fun i => siteTwoCopyTwirl (μ i) (U₁ i) (U₂ i) (O i)) := by
  classical
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  unfold mixedLocalTwirl2 productTwoCopy siteTwoCopyTwirl
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  have hsingle (u : I → S) :
      (((productOperator (fun i => (U₁ i (u i))ᴴ)) ⊗ₖ
          (productOperator (fun i => (U₂ i (u i))ᴴ))) *
        (Matrix.of fun (a b : (I → Fin d) × (I → Fin d)) =>
          ∏ i : I, O i (a.1 i, a.2 i) (b.1 i, b.2 i)) *
        ((productOperator (fun i => U₁ i (u i))) ⊗ₖ
          (productOperator (fun i => U₂ i (u i)))))
        (x₁, x₂) (y₁, y₂) =
      ∏ i : I, ((((U₁ i (u i))ᴴ ⊗ₖ (U₂ i (u i))ᴴ) * O i * (U₁ i (u i) ⊗ₖ U₂ i (u i)))
        (x₁ i, x₂ i) (y₁ i, y₂ i)) := by
    have hfactor (i : I) :
        ((((U₁ i (u i))ᴴ ⊗ₖ (U₂ i (u i))ᴴ) * O i * (U₁ i (u i) ⊗ₖ U₂ i (u i)))
          (x₁ i, x₂ i) (y₁ i, y₂ i)) =
        ∑ p : (Fin d × Fin d) × (Fin d × Fin d),
          ((U₁ i (u i))ᴴ (x₁ i) p.1.1 * (U₂ i (u i))ᴴ (x₂ i) p.1.2) *
            O i p.1 p.2 * (U₁ i (u i) p.2.1 (y₁ i) * U₂ i (u i) p.2.2 (y₂ i)) := by
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
      conv_rhs => rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    simp_rw [hfactor]
    rw [Fintype.prod_sum]
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, productOperator, Matrix.of_apply]
    simp_rw [Finset.sum_mul]
    rw [← Fintype.sum_prod_type']
    let e : (((I → Fin d) × (I → Fin d)) × ((I → Fin d) × (I → Fin d))) ≃
        (I → (Fin d × Fin d) × (Fin d × Fin d)) :=
      { toFun := fun ⟨z, w⟩ i => ((w.1 i, w.2 i), (z.1 i, z.2 i))
        invFun := fun p => ((fun i => (p i).2.1, fun i => (p i).2.2),
          (fun i => (p i).1.1, fun i => (p i).1.2))
        left_inv := by rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
        right_inv := by intro p; funext i; rfl }
    refine Fintype.sum_equiv e _ _ fun ⟨z, w⟩ => ?_
    simp only [e, Equiv.coe_fn_mk, ← Finset.prod_mul_distrib]
  simp_rw [hsingle, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : I) (s : S) =>
    ((μ i).prob s : ℂ) *
      ((((U₁ i s)ᴴ ⊗ₖ (U₂ i s)ᴴ) * O i * (U₁ i s ⊗ₖ U₂ i s)) (x₁ i, x₂ i) (y₁ i, y₂ i)))).symm

/-- Identity-setting site twirl leaves any two-copy site operator invariant. -/
theorem siteTwoCopyTwirl_one {S : Type} [Fintype S] {d : ℕ}
    (μ : FinDist S) (O : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    siteTwoCopyTwirl μ (fun _ => (1 : Operator d)) (fun _ => (1 : Operator d)) O = O := by
  unfold siteTwoCopyTwirl
  have h1 : ((1 : Operator d)ᴴ ⊗ₖ (1 : Operator d)ᴴ) * O * ((1 : Operator d) ⊗ₖ (1 : Operator d)) =
      O := by
    rw [Matrix.conjTranspose_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
  simp_rw [h1, ← Finset.sum_smul]
  have hmass : (∑ s : S, (μ.prob s : ℂ)) = 1 := by exact_mod_cast μ.sum_one
  rw [hmass, one_smul]

end QatlibClassicalShadows.Papers.ElbenTopo19.IsotropicTwirl
