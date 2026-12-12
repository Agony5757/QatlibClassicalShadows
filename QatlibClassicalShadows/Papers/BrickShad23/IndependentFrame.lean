module

public import QatlibClassicalShadows.Papers.BrickShad23.LocalTwirl
public import QatlibClassicalShadows.Papers.BrickShad23.PeriodicOperator
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # A full-support frame diagonal for independent two-qubit gate draws

We expand Eq. (20) over one gate per brick in each matching. The copies
share the gate on each brick. Distinct bricks and layers have independent
draws. The second layer may have a different traceless Pauli on every
brick. Lemma 6 enters through the local Schur–Weyl range of the gate law.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Matrix Kronecker BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QatlibClassicalShadows.Papers.BrickShad23.LocalTwirl
open QatlibClassicalShadows.Papers.BrickShad23.PeriodicOperator
open QatlibClassicalShadows.Papers.BrickShad23.PeriodicBounds

namespace QatlibClassicalShadows.Papers.BrickShad23.IndependentFrame

/-- Group the two qubits into bricks within each copy before taking a matrix entry. -/
def entry (M : Twin) (z : Bond × Bond) : ℂ :=
  M ((z.1.1.1,z.2.1.1),(z.1.1.2,z.2.1.2)) ((z.1.2.1,z.2.2.1),(z.1.2.2,z.2.2.2))

private theorem id_entry (z : Bond × Bond) :
    entry 1 z = (feature z.1 0 : ℂ) * (feature z.2 0 : ℂ) := by
  rcases z with ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨u,v⟩,⟨w,s⟩⟩⟩
  simp only [entry, Matrix.one_apply, feature, ite_eq_left, Prod.mk.injEq]
  split_ifs <;> simp_all

private theorem flip_entry (z : Bond × Bond) :
    entry flip z = (feature z.1 1 : ℂ) * (feature z.2 1 : ℂ) := by
  rcases z with ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨u,v⟩,⟨w,s⟩⟩⟩
  simp only [entry, LocalTwirl.flip, feature, one_ne_zero, ite_false, Prod.swap_prod_mk, Prod.mk.injEq]
  split_ifs <;> simp_all

private theorem first_entry {G : Type} [Fintype G] (μ : FinDist G) (U : G → Op)
    (hu : ∀ g, (U g)ᴴ * U g = 1) (hd : SwapRange μ U) (P : Op)
    (ht : P.trace = 1) (hp : (P*P).trace = 1) (z : Bond × Bond) :
    entry (moment μ U P) z = (1/20 : ℂ) * unshifted z.1 z.2 := by
  rw [measurement_moment μ U hu hd P ht hp]
  change (1/20 : ℂ) * (entry 1 z + entry flip z) = _
  rw [id_entry, flip_entry, unshifted_entry]
  push_cast
  rfl

private theorem second_entry {G : Type} [Fintype G] (μ : FinDist G) (U : G → Op)
    (hu : ∀ g, (U g)ᴴ * U g = 1) (hd : SwapRange μ U) (W : Op)
    (ht : W.trace = 0) (hp : (W*W).trace = 4) (z : Bond × Bond) :
    entry (moment μ U W) z = (1/15 : ℂ) * shifted z.1 z.2 := by
  rw [active_moment μ U hu hd W ht hp]
  change (1/15 : ℂ) * (4 * entry flip z - entry 1 z) = _
  rw [id_entry, flip_entry, shifted_entry]
  push_cast
  ring

/-- Pairs of neighboring doubled sites acted on by successive unshifted gates. -/
def firstSites : (n : ℕ) → Bond → Interior n → Interior n → Fin (n+1) → Bond × Bond
  | 0, l, x, y => fun _ => (l,(x,y))
  | n+1, l, x, y => Fin.cons (l,(x.1.1,y.1.1)) (firstSites n (x.1.2,y.1.2) x.2 y.2)

/-- Complementary edges on the ring, including the last-to-first periodic gate. -/
def lastSites : (n : ℕ) → Bond → Interior n → Interior n → Fin (n+1) → Bond × Bond
  | 0, r, x, y => fun _ => ((x,y),r)
  | n+1, r, x, y => Fin.cons ((x.1.1,y.1.1),(x.1.2,y.1.2)) (lastSites n r x.2 y.2)

private theorem prod_first (n : ℕ) (l : Bond) (x y : Interior n) :
    (∏ i, unshifted (firstSites n l x y i).1 (firstSites n l x y i).2) = upper n l x y := by
  induction n generalizing l with
  | zero => simp [firstSites, upper]
  | succ n ih => rw [Fin.prod_univ_succ]; simp [firstSites, upper, ih]

private theorem prod_last (n : ℕ) (r : Bond) (x y : Interior n) :
    (∏ i, shifted (lastSites n r x y i).1 (lastSites n r x y i).2) = lower n r x y := by
  induction n generalizing r with
  | zero => simp [lastSites, lower]
  | succ n ih => rw [Fin.prod_univ_succ]; simp [lastSites, lower, ih]

/-- Probability of the entire vector of independent draws, as a complex scalar. -/
def weight {G : Type} [Fintype G] {m : ℕ} (μ : FinDist G) (g : Fin m → G) : ℂ :=
  ∏ i, (μ.prob (g i) : ℂ)

/-- A sample's tensor-product entry. Each local conjugated operator occurs
twice, with the same sampled gate in its two copies. -/
def sample {G : Type} {m : ℕ} (U : G → Op) (A : Fin m → Op)
    (sites : Fin m → Bond × Bond) (g : Fin m → G) : ℂ :=
  ∏ j, entry ((U (g j) * A j * (U (g j))ᴴ) ⊗ₖ (U (g j) * A j * (U (g j))ᴴ)) (sites j)

private theorem mean_sample {G : Type} [Fintype G] {m : ℕ} (μ : FinDist G) (U : G → Op)
    (A : Fin m → Op) (sites : Fin m → Bond × Bond) :
    ∑ g, weight μ g * sample U A sites g = ∏ i, entry (moment μ U (A i)) (sites i) := by
  classical
  unfold weight sample
  simp_rw [← Finset.prod_mul_distrib]
  simpa only [Fintype.piFinset_univ, entry, moment, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul] using (Finset.sum_prod_piFinset (Finset.univ : Finset G)
      (fun (i : Fin m) (g : G) => (μ.prob g : ℂ) *
        entry ((U g * A i * (U g)ᴴ) ⊗ₖ (U g * A i * (U g)ᴴ)) (sites i)))

/-- The tensor product of independently conjugated local inputs for one matching. -/
def sampledLayer {G : Type} (n : ℕ)
    (edges : Bond → Interior n → Interior n → Fin (n+1) → Bond × Bond)
    (U : G → Op) (A : Fin (n+1) → Op) (g : Fin (n+1) → G) :
    Matrix (Site × Interior n) (Site × Interior n) ℂ :=
  fun x y => sample U A (edges (x.1,y.1) x.2 y.2) g

/-- Eq. (20) as a finite expectation of the trace of two sampled layers.
The input families give the local measurement seeds and Pauli factors.
The second gate law acts on the observable in the adjoint orientation. -/
def frameDiagonal {G H : Type} [Fintype G] [Fintype H] (n : ℕ)
    (μ : FinDist G) (ν : FinDist H) (U : G → Op) (V : H → Op)
    (P W : Fin (n+1) → Op) : ℂ :=
  ∑ g, ∑ h, (weight μ g * weight ν h) *
    ((sampledLayer n (firstSites n) U P g) * (sampledLayer n (lastSites n) V W h)).trace

/-- The finite independent-gate frame diagonal equals Eq. (10) on a
fully supported shifted matching for every positive number of bricks.
The only local design input is the identity/swap commutant range. -/
theorem periodic_frame_diagonal {G H : Type} [Fintype G] [Fintype H] (n : ℕ)
    (μ : FinDist G) (ν : FinDist H) (U : G → Op) (V : H → Op)
    (hu : ∀ g, (U g)ᴴ * U g = 1) (hv : ∀ h, (V h)ᴴ * V h = 1)
    (du : SwapRange μ U) (dv : SwapRange ν V) (P W : Fin (n+1) → Op)
    (p1 : ∀ i, (P i).trace = 1) (p2 : ∀ i, (P i * P i).trace = 1)
    (w0 : ∀ i, (W i).trace = 0) (w2 : ∀ i, (W i * W i).trace = 4) :
    frameDiagonal n μ ν U V P W = (periodicFactor n : ℂ) := by
  have upperMean : (∑ g, weight μ g • sampledLayer n (firstSites n) U P g) =
      (1/20 : ℂ)^(n+1) • (firstLayer n).map Complex.ofRealHom := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, sampledLayer, smul_eq_mul, Matrix.map_apply,
      firstLayer, Complex.ofRealHom_eq_coe]
    rw [mean_sample]
    simp_rw [first_entry μ U hu du _ (p1 _) (p2 _)]
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.ofReal_prod, prod_first]
  have lowerMean : (∑ h, weight ν h • sampledLayer n (lastSites n) V W h) =
      (1/15 : ℂ)^(n+1) • (secondLayer n).map Complex.ofRealHom := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, sampledLayer, smul_eq_mul, Matrix.map_apply,
      secondLayer, Complex.ofRealHom_eq_coe]
    rw [mean_sample]
    simp_rw [second_entry ν V hv dv _ (w0 _) (w2 _)]
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.ofReal_prod, prod_last]
  have htrace : frameDiagonal n μ ν U V P W =
      ((∑ g, weight μ g • sampledLayer n (firstSites n) U P g) *
        (∑ h, weight ν h • sampledLayer n (lastSites n) V W h)).trace := by
    simp only [frameDiagonal, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, mul_assoc, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro g _
    ring
  rw [htrace, upperMean, lowerMean, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul,
    Matrix.trace_smul, Matrix.trace_smul, ← AddMonoidHom.map_trace]
  simp only [smul_eq_mul, Complex.ofRealHom_eq_coe]
  rw [← normalized_operator_trace n]
  push_cast
  rw [← mul_assoc, ← mul_pow]
  rw [show (1/20 : ℂ) * (1/15 : ℂ) = (300 : ℂ)⁻¹ by norm_num,
    inv_pow, div_eq_mul_inv, mul_comm]

end QatlibClassicalShadows.Papers.BrickShad23.IndependentFrame
