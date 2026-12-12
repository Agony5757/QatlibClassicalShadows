module

public import QatlibClassicalShadows.Papers.BrickShad23.PeriodicTransfer

/-! # The periodic operator trace of a fully supported brickwork round

In Eq. (15) of [BrickShad23], an unshifted brick contributes the identity
plus the flip of both copies. A shifted full-support brick contributes four
times the flip minus the identity. We contract these operators in the
computational basis of the doubled qubits, keeping their half-brick shift.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open QatlibClassicalShadows.Papers.BrickShad23.PeriodicTransfer
open QatlibClassicalShadows.Papers.BrickShad23.PeriodicBounds

namespace QatlibClassicalShadows.Papers.BrickShad23.PeriodicOperator

/-- Basis of a qubit in two copies of the physical register. -/
abbrev Site := Fin 2 × Fin 2

/-- Row and column indices of a single doubled-qubit matrix element. -/
abbrev Bond := Site × Site

/-- Computational-basis matrix elements of the identity and copy exchange. -/
def feature : Matrix Bond (Fin 2) ℝ := fun xy a =>
  if a = 0 then (if xy.1 = xy.2 then 1 else 0)
  else (if xy.1.swap = xy.2 then 1 else 0)

private theorem feat_symm (x y : Site) (a : Fin 2) :
    feature (x, y) a = feature (y, x) a := by
  rcases x with ⟨i,j⟩
  rcases y with ⟨k,l⟩
  simp only [feature, Prod.mk.injEq, Prod.swap_prod_mk]
  simp only [eq_comm, and_comm]

/-- The local unshifted matrix element of the operator I + F. -/
def unshifted : Matrix Bond Bond ℝ := feature * feature.transpose

/-- The local shifted matrix element of the full-support operator 4F − I. -/
def shifted : Matrix Bond Bond ℝ :=
  feature * Matrix.diagonal (fun a : Fin 2 => if a = 0 then (-1 : ℝ) else 4) *
    feature.transpose

/-- The unshifted brick acts either as the identity on both sites or as copy exchange on both. -/
theorem unshifted_entry (x y : Bond) :
    unshifted x y = feature x 0 * feature y 0 + feature x 1 * feature y 1 := by
  simp [unshifted, Matrix.mul_apply, Fin.sum_univ_two]

/-- The traceless Pauli second-moment brick weights the two-site flip by four. -/
theorem shifted_entry (x y : Bond) :
    shifted x y = 4 * feature x 1 * feature y 1 - feature x 0 * feature y 0 := by
  simp [shifted, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
  ring

private theorem shifted_symm (x y u v : Site) :
    shifted (y,x) (v,u) = shifted (x,y) (u,v) := by
  simp only [shifted_entry, feat_symm y x, feat_symm v u]

/-- Interior site indices of a cut ring of k + 1 bricks: one terminal
site for a single brick, and two further sites per additional brick. -/
def Interior : ℕ → Type
  | 0 => Site
  | n + 1 => (Site × Site) × Interior n

instance interiorFinite : (n : ℕ) → Fintype (Interior n)
  | 0 => inferInstanceAs (Fintype Site)
  | n + 1 => by
    letI : Fintype (Interior n) := interiorFinite n
    exact inferInstanceAs (Fintype ((Site × Site) × Interior n))

/-- Tensor product of the unshifted nearest-neighbor bricks in the cut register. -/
def upper : (n : ℕ) → Bond → Interior n → Interior n → ℝ
  | 0, l, x, y => unshifted l (x,y)
  | n + 1, l, x, y =>
    unshifted l (x.1.1,y.1.1) * upper n (x.1.2,y.1.2) x.2 y.2

/-- Tensor product on the complementary matching, with the last site
paired with the right boundary. Identifying boundaries closes the ring. -/
def lower : (n : ℕ) → Bond → Interior n → Interior n → ℝ
  | 0, r, x, y => shifted (x,y) r
  | n + 1, r, x, y =>
    shifted (x.1.1,y.1.1) (x.1.2,y.1.2) * lower n r x.2 y.2

private theorem lower_symm (n : ℕ) (l r : Site) (x y : Interior n) :
    lower n (r,l) y x = lower n (l,r) x y := by
  induction n with
  | zero => exact shifted_symm _ _ _ _
  | succ n ih => simp only [lower, shifted_symm x.1.1 y.1.1 x.1.2 y.1.2, ih]

/-- Full two-copy operator for the first matching on the periodic register. -/
def firstLayer (n : ℕ) : Matrix (Site × Interior n) (Site × Interior n) ℝ :=
  fun x y => upper n (x.1,y.1) x.2 y.2

/-- Second matching shifted by one qubit, including the seam at the anchor. -/
def secondLayer (n : ℕ) : Matrix (Site × Interior n) (Site × Interior n) ℝ :=
  fun x y => lower n (x.1,y.1) x.2 y.2

private theorem pair_sum {A B : Type} [Fintype A] [Fintype B]
    (f : ((A × B) × (A × B)) → ℝ) :
    ∑ xy, f xy = ∑ a : A × A, ∑ b : B × B, f ((a.1,b.1),(a.2,b.2)) := by
  calc
    _ = ∑ z : (A × A) × (B × B), f ((z.1.1,z.2.1),(z.1.2,z.2.2)) :=
      ((Equiv.prodProdProdComm A A B B).sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _

private def cut (n : ℕ) (l r : Bond) : ℝ :=
  ∑ xy : Interior n × Interior n, upper n l xy.1 xy.2 * lower n r xy.1 xy.2

private theorem cut_succ (n : ℕ) (l r : Bond) :
    cut (n+1) l r = ∑ b : Bond, ∑ c : Bond, unshifted l b * shifted b c * cut n c r := by
  calc
    _ = ∑ h : (Site × Site) × (Site × Site),
        unshifted l (h.1.1,h.2.1) * shifted (h.1.1,h.2.1) (h.1.2,h.2.2) *
          cut n (h.1.2,h.2.2) r := by
      let summand := fun xy : Interior (n+1) × Interior (n+1) =>
        upper (n+1) l xy.1 xy.2 * lower (n+1) r xy.1 xy.2
      change (∑ xy, summand xy) = _
      exact (pair_sum (A := Site × Site) (B := Interior n) summand).trans (by
        apply Finset.sum_congr rfl
        intro h _
        unfold cut
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro xy _
        dsimp only [summand, upper, lower]
        ring)
    _ = _ := pair_sum _

private theorem cut_power (n : ℕ) (l r : Bond) :
    cut n l r = ((unshifted * shifted) ^ (n + 1)) l r := by
  induction n generalizing l r with
  | zero => simp [cut, upper, lower, Matrix.mul_apply]; rfl
  | succ n ih =>
    rw [cut_succ, pow_succ' (unshifted * shifted) (n+1), Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Finset.mul_sum, ih, mul_assoc]

private theorem gram : feature.transpose * feature = !![4,2;2,4] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;> norm_num [feature]

private theorem compressed : feature.transpose * (shifted * feature) = transfer := by
  have hf : feature.transpose * (shifted * feature) =
      (feature.transpose * feature) *
      Matrix.diagonal (fun a : Fin 2 => if a = 0 then (-1 : ℝ) else 4) *
      (feature.transpose * feature) := by
    simp only [shifted, Matrix.mul_assoc]
  rw [hf, gram, transfer_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply]

private theorem rect_power {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (B : Matrix n m ℝ) (k : ℕ) :
    (A * B) ^ (k+1) = A * ((B*A)^k) * B := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (A*B) (k+1), ih, pow_succ (B*A) k]
    simp only [Matrix.mul_assoc]

/-- Eq. (15) for every nonempty ring: tracing the two staggered physical
operators is exactly the two-state transfer trace with the same brick count. -/
theorem periodic_operator_trace (n : ℕ) :
    (firstLayer n * secondLayer n).trace = (transfer ^ (n+1)).trace := by
  have hcut : (firstLayer n * secondLayer n).trace = ∑ l : Bond, cut n l l := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, firstLayer, secondLayer, lower_symm n]
    rw [← Fintype.sum_prod_type']
    exact pair_sum _
  rw [hcut]
  simp_rw [cut_power]
  change ((unshifted * shifted) ^ (n+1)).trace = _
  rw [unshifted, Matrix.mul_assoc, rect_power, Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc, compressed]
  rw [← pow_succ']

/-- Normalizing the physical double-layer trace by the two local twirl factors
20 and 15 gives the full-support periodic factor in Eq. (10). -/
theorem normalized_operator_trace (n : ℕ) :
    (firstLayer n * secondLayer n).trace / (300 : ℝ) ^ (n+1) = periodicFactor n := by
  rw [periodic_operator_trace, factor_from_transfer]

end QatlibClassicalShadows.Papers.BrickShad23.PeriodicOperator
