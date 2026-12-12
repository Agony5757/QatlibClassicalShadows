module

public import QatlibClassicalShadows.Papers.EquatStabSh25.PhaseParityCompile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Appendix G linear nearest-neighbor (LNN) 2n-depth CNOT realization and Theorem 3

[EquatStabSh25], Theorem 3, Appendix C, and Appendix G (Eqs. (G1)–(G5)), replace
the long-range CZ phase layer with a linear nearest-neighbor (LNN) CNOT network
interleaved with merged single-qubit `ZMod 4` phase gates.

Working in the prefix-parity gap representation (`y_k = x_0 ⊕ ⋯ ⊕ x_{k-1}` for
`k ∈ {0, …, n}`), each alternating 2-layer nearest-neighbor CNOT half-step
performs one odd-even transposition step on the `n + 1` prefix gaps. For every
`n ≥ 1` (both odd and even), `n + 1` half-steps reverse the qubit order (`REV`)
and visit every contiguous interval parity `[a, b) = y_a ⊕ y_b` exactly once.
Executing the first `n` half-steps (exact depth `2 n` nearest-neighbor CNOT
layers, `n (n - 1)` CNOT gates) followed by the final phase layer and Hadamard
readout absorbs the final 2 CNOT layers and qubit reversal into an explicit
`O(n)` classical XOR-and-reversal postprocessing map, reproducing the exact
ESPOVM and RESPOVM Born laws.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped BigOperators ComplexOrder
open Finset Matrix
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open QatlibClassicalShadows.Papers.EquatStabSh25.CZSchedule
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexTensorMoment
open QatlibClassicalShadows.Papers.EquatStabSh25.PhaseParityCompile
open QatlibClassicalShadows.Papers.EquatStabSh25.RealMatrixProtocol
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction
open QatlibClassicalShadows.Papers.EquatStabSh25.ScheduledReadout

namespace QatlibClassicalShadows.Papers.EquatStabSh25.LinearNNCircuit

section NNCnotModel

/-- A linear nearest-neighbor CNOT gate acting on two adjacent wires `|ctrl - targ| = 1`. -/
structure NNCnotGate (n : ℕ) where
  ctrl : Fin n
  targ : Fin n
  adjacent : ctrl.val + 1 = targ.val ∨ targ.val + 1 = ctrl.val

/-- Computational-basis action of a single nearest-neighbor CNOT gate. -/
def NNCnotGate.applyBit {n : ℕ} (g : NNCnotGate n) (v : Fin n → Bool) : Fin n → Bool :=
  Function.update v g.targ (xor (v g.targ) (v g.ctrl))

/-- Permutation matrix of a single nearest-neighbor CNOT gate. -/
def NNCnotGate.matrix {n : ℕ} (g : NNCnotGate n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x => if y = g.applyBit x then 1 else 0

/-- A parallel layer of nearest-neighbor CNOT gates. -/
abbrev NNCnotLayer (n : ℕ) := List (NNCnotGate n)

/-- Two nearest-neighbor CNOT gates touch disjoint wires. -/
def GatesDisjoint {n : ℕ} (g h : NNCnotGate n) : Prop :=
  g.ctrl ≠ h.ctrl ∧ g.ctrl ≠ h.targ ∧ g.targ ≠ h.ctrl ∧ g.targ ≠ h.targ

/-- All gates in a parallel layer act on pairwise disjoint wires (depth 1). -/
def LayerDisjoint {n : ℕ} (L : NNCnotLayer n) : Prop :=
  L.Pairwise GatesDisjoint

/-- Basis-state action of a list of CNOT gates applied left-to-right. -/
def applyLayer {n : ℕ} : NNCnotLayer n → (Fin n → Bool) → (Fin n → Bool)
  | [], v => v
  | g :: gs, v => applyLayer gs (g.applyBit v)

/-- Unitary matrix of a list of CNOT gates applied left-to-right (`U_gs * U_g`). -/
def layerMatrix {n : ℕ} : NNCnotLayer n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | [] => 1
  | g :: gs => layerMatrix gs * g.matrix

private theorem mul_perm_matrix {α : Type} [Fintype α] [DecidableEq α]
    (f h : α → α) :
    (Matrix.of fun y z : α => if y = h z then (1 : ℂ) else 0) *
      (Matrix.of fun z x : α => if z = f x then (1 : ℂ) else 0) =
      Matrix.of fun y x : α => if y = h (f x) then (1 : ℂ) else 0 := by
  ext y x
  simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem layerMatrix_eq {n : ℕ} (L : NNCnotLayer n) :
    layerMatrix L = Matrix.of fun y x => if y = applyLayer L x then 1 else 0 := by
  induction L with
  | nil =>
      ext y x
      by_cases h : y = x <;> simp [layerMatrix, applyLayer, Matrix.one_apply, h]
  | cons g gs ih =>
      rw [layerMatrix, ih, NNCnotGate.matrix, mul_perm_matrix]
      rfl

/-- Right-directed nearest-neighbor CNOT layer `CNOT_{k → k+1}` for wires `k` with
`k % 2 ≠ parity` (so targets are wires with parity `parity`). -/
def rightHalfLayer {n : ℕ} (parity : Bool) : NNCnotLayer n :=
  (List.finRange n).filterMap fun k =>
    if hlt : k.val + 1 < n then
      if decide (k.val % 2 = 1) = !parity then
        some ⟨k, ⟨k.val + 1, hlt⟩, Or.inl rfl⟩
      else none
    else none

/-- Left-directed nearest-neighbor CNOT layer `CNOT_{k+1 → k}` for wires `k` with
`k % 2 = parity` (so targets are wires with parity `parity`). -/
def leftHalfLayer {n : ℕ} (parity : Bool) : NNCnotLayer n :=
  (List.finRange n).filterMap fun k =>
    if hlt : k.val + 1 < n then
      if decide (k.val % 2 = 1) = parity then
        some ⟨⟨k.val + 1, hlt⟩, k, Or.inr rfl⟩
      else none
    else none

/-- Target-parity half-step transformation on computational bitstrings:
every wire `i` with `i % 2 = parity` is XORed with its available nearest neighbors. -/
def halfStepParity {n : ℕ} (parity : Bool) (v : Fin n → Bool) (i : Fin n) : Bool :=
  if decide (i.val % 2 = 1) = parity then
    let leftBit := if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else false
    let rightBit := if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else false
    xor (xor (v i) leftBit) rightBit
  else v i

private theorem list_pairwise_filterMap {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    {f : α → Option β} {l : List α} (hl : l.Pairwise R)
    (hf : ∀ a b ga gb, R a b → f a = some ga → f b = some gb → S ga gb) :
    (l.filterMap f).Pairwise S := by
  induction hl with
  | nil => simp
  | cons hhead htail ih =>
      rename_i a l
      cases hfa : f a with
      | none => simpa [hfa] using ih
      | some ga =>
          simp only [List.filterMap_cons, hfa, List.pairwise_cons]
          refine ⟨?_, ih⟩
          intro gb hgb
          rw [List.mem_filterMap] at hgb
          rcases hgb with ⟨b, hb, hfb⟩
          exact hf a b ga gb (hhead b hb) hfa hfb

/-- All gates in `rightHalfLayer` touch pairwise disjoint wires (depth 1). -/
theorem rightHalfLayer_disjoint {n : ℕ} (parity : Bool) :
    LayerDisjoint (rightHalfLayer (n := n) parity) := by
  unfold LayerDisjoint rightHalfLayer
  refine list_pairwise_filterMap (List.pairwise_lt_finRange n) ?_
  intro a b ga gb hab hfa hfb
  split_ifs at hfa with ha1 ha2
  simp only [Option.some.injEq] at hfa
  subst hfa
  split_ifs at hfb with hb1 hb2
  simp only [Option.some.injEq] at hfb
  subst hfb
  have hpar : a.val % 2 = b.val % 2 := by
    have h := ha2.trans hb2.symm
    by_cases ha : a.val % 2 = 1 <;> by_cases hb : b.val % 2 = 1 <;> simp_all
  have hdiff : a.val + 2 ≤ b.val := by
    have hlt : a.val < b.val := hab
    omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
    have hval := congrArg Fin.val heq <;> dsimp at hval <;> omega

/-- All gates in `leftHalfLayer` touch pairwise disjoint wires (depth 1). -/
theorem leftHalfLayer_disjoint {n : ℕ} (parity : Bool) :
    LayerDisjoint (leftHalfLayer (n := n) parity) := by
  unfold LayerDisjoint leftHalfLayer
  refine list_pairwise_filterMap (List.pairwise_lt_finRange n) ?_
  intro a b ga gb hab hfa hfb
  split_ifs at hfa with ha1 ha2
  simp only [Option.some.injEq] at hfa
  subst hfa
  split_ifs at hfb with hb1 hb2
  simp only [Option.some.injEq] at hfb
  subst hfb
  have hpar : a.val % 2 = b.val % 2 := by
    have h := ha2.trans hb2.symm
    by_cases ha : a.val % 2 = 1 <;> by_cases hb : b.val % 2 = 1 <;> simp_all
  have hdiff : a.val + 2 ≤ b.val := by
    have hlt : a.val < b.val := hab
    omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
    have hval := congrArg Fin.val heq <;> dsimp at hval <;> omega

/-- Exact gate count of one 2-layer nearest-neighbor CNOT half-step: `n - 1` CNOT gates. -/
theorem halfStep_gate_count (n : ℕ) (parity : Bool) :
    (rightHalfLayer (n := n) parity).length + (leftHalfLayer (n := n) parity).length = n - 1 := by
  unfold rightHalfLayer leftHalfLayer
  let fR : Fin n → Option (NNCnotGate n) := fun k =>
    if hlt : k.val + 1 < n then
      if decide (k.val % 2 = 1) = !parity then
        some ⟨k, ⟨k.val + 1, hlt⟩, Or.inl rfl⟩
      else none
    else none
  let fL : Fin n → Option (NNCnotGate n) := fun k =>
    if hlt : k.val + 1 < n then
      if decide (k.val % 2 = 1) = parity then
        some ⟨⟨k.val + 1, hlt⟩, k, Or.inr rfl⟩
      else none
    else none
  change ((List.finRange n).filterMap fR).length + ((List.finRange n).filterMap fL).length = n - 1
  have hsum : ∀ l : List (Fin n),
      (l.filterMap fR).length + (l.filterMap fL).length =
        (l.filter fun k => decide (k.val + 1 < n)).length := by
    intro l
    induction l with
    | nil => simp
    | cons k ks ih =>
        by_cases hlt : k.val + 1 < n
        · by_cases hp : decide (k.val % 2 = 1) = parity
          · have hR : fR k = none := by
              dsimp only [fR]; rw [dite_eq_left hlt]
              have : decide (k.val % 2 = 1) ≠ !parity := by rw [hp]; cases parity <;> decide
              simp [this]
            have hL : fL k = some ⟨⟨k.val + 1, hlt⟩, k, Or.inr rfl⟩ := by
              dsimp only [fL]; rw [dite_eq_left hlt]; simp [hp]
            rw [List.filterMap_cons, hR, List.filterMap_cons, hL, List.filter_cons]
            simp only [decide_eq_true_eq.mpr hlt, ↓reduceIte, List.length_cons]
            omega
          · have hnp : decide (k.val % 2 = 1) = !parity := by
              cases h1 : decide (k.val % 2 = 1) <;> cases parity <;> simp_all
            have hR : fR k = some ⟨k, ⟨k.val + 1, hlt⟩, Or.inl rfl⟩ := by
              dsimp only [fR]; rw [dite_eq_left hlt]; simp [hnp]
            have hL : fL k = none := by
              dsimp only [fL]; rw [dite_eq_left hlt]; simp [hp]
            rw [List.filterMap_cons, hR, List.filterMap_cons, hL, List.filter_cons]
            simp only [decide_eq_true_eq.mpr hlt, ↓reduceIte, List.length_cons]
            omega
        · have hR : fR k = none := by dsimp only [fR]; exact dite_eq_right hlt
          have hL : fL k = none := by dsimp only [fL]; exact dite_eq_right hlt
          rw [List.filterMap_cons, hR, List.filterMap_cons, hL, List.filter_cons]
          simp only [decide_eq_false_iff_not.mpr hlt]
          exact ih
  rw [hsum (List.finRange n)]
  have hcard : ((List.finRange n).filter fun k : Fin n => decide (k.val + 1 < n)).length =
      (Finset.univ.filter fun k : Fin n => k.val + 1 < n).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1
    ext k
    simp
  rw [hcard]
  cases n with
  | zero => simp
  | succ m =>
      have hset : (Finset.univ.filter fun k : Fin (m + 1) => k.val + 1 < m + 1) =
          Finset.univ.erase (Fin.last m) := by
        ext k
        have hk : k.val < m + 1 := k.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq,
          Fin.ext_iff, Fin.val_last]
        omega
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private theorem applyLayer_parity_general {n : ℕ} (L : NNCnotLayer n) (parity : Bool)
    (hctrl : ∀ g ∈ L, decide (g.ctrl.val % 2 = 1) ≠ parity)
    (htarg : ∀ g ∈ L, decide (g.targ.val % 2 = 1) = parity)
    (hnodup : (L.map NNCnotGate.targ).Nodup)
    (v : Fin n → Bool) (i : Fin n) :
    applyLayer L v i =
      if h : ∃ g ∈ L, g.targ = i then
        xor (v i) (v (Classical.choose h).ctrl)
      else v i := by
  induction L generalizing v with
  | nil => simp [applyLayer]
  | cons g gs ih =>
      simp only [List.map_cons, List.nodup_cons] at hnodup
      have hctrl_g : decide (g.ctrl.val % 2 = 1) ≠ parity := hctrl g (List.mem_cons_self ..)
      have htarg_g : decide (g.targ.val % 2 = 1) = parity := htarg g (List.mem_cons_self ..)
      have hctrl_gs : ∀ h ∈ gs, decide (h.ctrl.val % 2 = 1) ≠ parity :=
        fun h hh => hctrl h (List.mem_cons_of_mem _ hh)
      have htarg_gs : ∀ h ∈ gs, decide (h.targ.val % 2 = 1) = parity :=
        fun h hh => htarg h (List.mem_cons_of_mem _ hh)
      rw [applyLayer, ih hctrl_gs htarg_gs hnodup.2]
      by_cases hgi : g.targ = i
      · subst hgi
        have hnot : ¬ ∃ h ∈ gs, h.targ = g.targ := by
          rintro ⟨h, hh, hht⟩
          exact hnodup.1 (List.mem_map.mpr ⟨h, hh, hht⟩)
        have hex : ∃ h ∈ g :: gs, h.targ = g.targ := ⟨g, List.mem_cons_self .., rfl⟩
        have hch : Classical.choose hex = g := by
          rcases Classical.choose_spec hex with ⟨hmem, ht⟩
          rcases List.mem_cons.mp hmem with heq | hgs
          · exact heq
          · exact False.elim (hnot ⟨_, hgs, ht⟩)
        simp only [hnot, ↓reduceDIte, hex, hch, NNCnotGate.applyBit, Function.update_self]
      · have hiff : (∃ h ∈ g :: gs, h.targ = i) ↔ (∃ h ∈ gs, h.targ = i) := by
          constructor
          · rintro ⟨h, hh, ht⟩
            rcases List.mem_cons.mp hh with rfl | hgs
            · exact False.elim (hgi ht)
            · exact ⟨h, hgs, ht⟩
          · rintro ⟨h, hh, ht⟩
            exact ⟨h, List.mem_cons_of_mem _ hh, ht⟩
        by_cases hgs_ex : ∃ h ∈ gs, h.targ = i
        · have hex : ∃ h ∈ g :: gs, h.targ = i := hiff.mpr hgs_ex
          have hchoose_eq : Classical.choose hex = Classical.choose hgs_ex := by
            have h1 := Classical.choose_spec hex
            have h2 := Classical.choose_spec hgs_ex
            have h1_gs : Classical.choose hex ∈ gs := by
              rcases List.mem_cons.mp h1.1 with heq | hmem
              · exact False.elim (hgi (heq ▸ h1.2))
              · exact hmem
            -- both are in gs with same targ; wait: we need g.targ ≠ ctrl!
            -- Better: since targ is nodup in gs, two gates in gs with same targ are identical?
            -- Actually we only know `(gs.map targ).Nodup` which proves `h1 = h2` directly!
            have hidx : ∀ {l : NNCnotLayer n} {a b : NNCnotGate n},
                (l.map NNCnotGate.targ).Nodup → a ∈ l → b ∈ l → a.targ = b.targ → a = b := by
              intro l
              induction l with
              | nil => intro a b _ ha; cases ha
              | cons x xs ihl =>
                  intro a b hnd ha hb hab
                  simp only [List.map_cons, List.nodup_cons] at hnd
                  rcases List.mem_cons.mp ha with rfl | ha' <;>
                    rcases List.mem_cons.mp hb with rfl | hb'
                  · rfl
                  · exact False.elim (hnd.1 (List.mem_map.mpr ⟨b, hb', hab.symm⟩))
                  · exact False.elim (hnd.1 (List.mem_map.mpr ⟨a, ha', hab⟩))
                  · exact ihl hnd.2 ha' hb' hab
            exact hidx hnodup.2 h1_gs h2.1 (h1.2.trans h2.2.symm)
          have hcne : (Classical.choose hgs_ex).ctrl ≠ g.targ := by
            intro hc
            have h1 := hctrl_gs _ (Classical.choose_spec hgs_ex).1
            rw [hc, htarg_g] at h1
            exact h1 rfl
          simp only [hgs_ex, hex, ↓reduceDIte, hchoose_eq, NNCnotGate.applyBit,
            Function.update_of_ne (Ne.symm hgi), Function.update_of_ne hcne]
        · have hnot : ¬ ∃ h ∈ g :: gs, h.targ = i := fun h => hgs_ex (hiff.mp h)
          simp only [hgs_ex, hnot, ↓reduceDIte, NNCnotGate.applyBit,
            Function.update_of_ne (Ne.symm hgi)]

private theorem layer_targ_nodup {n : ℕ} (L : NNCnotLayer n) (hL : LayerDisjoint L) :
    (L.map NNCnotGate.targ).Nodup := by
  induction hL with
  | nil => simp
  | cons hhead htail ih =>
      rename_i g gs
      simp only [List.map_cons, List.nodup_cons, List.mem_map]
      refine ⟨?_, ih⟩
      rintro ⟨h, hh, ht⟩
      exact (hhead h hh).2.2.2 ht.symm

/-- Applying `rightHalfLayer parity` followed by `leftHalfLayer parity` executes the
exact 2-layer nearest-neighbor CNOT half-step `halfStepParity parity`. -/
theorem halfStep_layer_action {n : ℕ} (parity : Bool) (v : Fin n → Bool) :
    applyLayer (leftHalfLayer parity) (applyLayer (rightHalfLayer parity) v) =
      halfStepParity parity v := by
  have hr_ctrl : ∀ g ∈ rightHalfLayer (n := n) parity, decide (g.ctrl.val % 2 = 1) ≠ parity := by
    intro g hg
    simp only [rightHalfLayer, List.mem_filterMap, List.mem_finRange, true_and] at hg
    rcases hg with ⟨k, hk⟩
    split_ifs at hk with h1 h2
    simp only [Option.some.injEq] at hk
    subst hk
    rw [h2]; cases parity <;> decide
  have hr_targ : ∀ g ∈ rightHalfLayer (n := n) parity, decide (g.targ.val % 2 = 1) = parity := by
    intro g hg
    simp only [rightHalfLayer, List.mem_filterMap, List.mem_finRange, true_and] at hg
    rcases hg with ⟨k, hk⟩
    split_ifs at hk with h1 h2
    simp only [Option.some.injEq] at hk
    subst hk
    dsimp
    have hmod : (k.val + 1) % 2 = 1 ↔ k.val % 2 ≠ 1 := by omega
    cases parity <;> simp_all
  have hl_ctrl : ∀ g ∈ leftHalfLayer (n := n) parity, decide (g.ctrl.val % 2 = 1) ≠ parity := by
    intro g hg
    simp only [leftHalfLayer, List.mem_filterMap, List.mem_finRange, true_and] at hg
    rcases hg with ⟨k, hk⟩
    split_ifs at hk with h1 h2
    simp only [Option.some.injEq] at hk
    subst hk
    dsimp
    have hmod : (k.val + 1) % 2 = 1 ↔ k.val % 2 ≠ 1 := by omega
    cases parity <;> simp_all
  have hl_targ : ∀ g ∈ leftHalfLayer (n := n) parity, decide (g.targ.val % 2 = 1) = parity := by
    intro g hg
    simp only [leftHalfLayer, List.mem_filterMap, List.mem_finRange, true_and] at hg
    rcases hg with ⟨k, hk⟩
    split_ifs at hk with h1 h2
    simp only [Option.some.injEq] at hk
    subst hk
    exact h2
  have hright_eval : ∀ i : Fin n,
      applyLayer (rightHalfLayer parity) v i =
        if decide (i.val % 2 = 1) = parity then
          xor (v i) (if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else false)
        else v i := by
    intro i
    rw [applyLayer_parity_general _ parity hr_ctrl hr_targ
      (layer_targ_nodup _ (rightHalfLayer_disjoint parity))]
    by_cases hp : decide (i.val % 2 = 1) = parity
    · by_cases hi : 0 < i.val
      · have hex : ∃ g ∈ rightHalfLayer (n := n) parity, g.targ = i := by
          let k : Fin n := ⟨i.val - 1, by omega⟩
          have hklt : k.val + 1 < n := by dsimp [k]; omega
          have hkpar : decide (k.val % 2 = 1) = !parity := by
            dsimp [k]
            have hmod : (i.val - 1) % 2 = 1 ↔ i.val % 2 ≠ 1 := by omega
            cases parity <;> simp_all
          refine ⟨⟨k, ⟨k.val + 1, hklt⟩, Or.inl rfl⟩, ?_, Fin.ext (by dsimp [k]; omega)⟩
          simp only [rightHalfLayer, List.mem_filterMap, List.mem_finRange, true_and]
          exact ⟨k, by simp [hklt, hkpar]⟩
        have hctrl_val : (Classical.choose hex).ctrl = ⟨i.val - 1, by omega⟩ := by
          rcases Classical.choose_spec hex with ⟨hmem, htarg⟩
          generalize Classical.choose hex = g0 at hmem htarg ⊢
          simp only [rightHalfLayer, List.mem_filterMap, List.mem_finRange, true_and] at hmem
          rcases hmem with ⟨k, hk⟩
          split_ifs at hk with h1 h2
          simp only [Option.some.injEq] at hk
          subst hk
          have hv := congrArg Fin.val htarg
          dsimp at hv
          apply Fin.ext
          dsimp
          omega
        simp [hp, hi, hex, hctrl_val]
      · have hnot : ¬ ∃ g ∈ rightHalfLayer (n := n) parity, g.targ = i := by
          rintro ⟨g, hmem, htarg⟩
          simp only [rightHalfLayer, List.mem_filterMap, List.mem_finRange, true_and] at hmem
          rcases hmem with ⟨k, hk⟩
          split_ifs at hk with h1 h2
          simp only [Option.some.injEq] at hk
          rw [← hk] at htarg
          have hv := congrArg Fin.val htarg
          dsimp at hv; omega
        simp [hp, hi, hnot]
    · have hnot : ¬ ∃ g ∈ rightHalfLayer (n := n) parity, g.targ = i := by
        rintro ⟨g, hmem, htarg⟩
        have := hr_targ g hmem
        rw [htarg] at this
        exact hp this
      simp [hp, hnot]
  funext i
  rw [applyLayer_parity_general _ parity hl_ctrl hl_targ
    (layer_targ_nodup _ (leftHalfLayer_disjoint parity))]
  by_cases hp : decide (i.val % 2 = 1) = parity
  · by_cases hi : i.val + 1 < n
    · have hex : ∃ g ∈ leftHalfLayer (n := n) parity, g.targ = i := by
        refine ⟨⟨⟨i.val + 1, hi⟩, i, Or.inr rfl⟩, ?_, rfl⟩
        simp only [leftHalfLayer, List.mem_filterMap, List.mem_finRange, true_and]
        exact ⟨i, by simp [hi, hp]⟩
      have hctrl_val : (Classical.choose hex).ctrl = ⟨i.val + 1, hi⟩ := by
        rcases Classical.choose_spec hex with ⟨hmem, htarg⟩
        generalize Classical.choose hex = g0 at hmem htarg ⊢
        simp only [leftHalfLayer, List.mem_filterMap, List.mem_finRange, true_and] at hmem
        rcases hmem with ⟨k, hk⟩
        split_ifs at hk with h1 h2
        simp only [Option.some.injEq] at hk
        subst hk
        dsimp at htarg ⊢
        subst htarg; rfl
      have hctrl_par : decide ((i.val + 1) % 2 = 1) ≠ parity := by
        have hmod : (i.val + 1) % 2 = 1 ↔ i.val % 2 ≠ 1 := by omega
        cases parity <;> simp_all
      simp only [hex, ↓reduceDIte, hctrl_val, hright_eval, hp, hi, hctrl_par, ↓reduceIte,
        halfStepParity]
    · have hnot : ¬ ∃ g ∈ leftHalfLayer (n := n) parity, g.targ = i := by
        rintro ⟨g, hmem, htarg⟩
        simp only [leftHalfLayer, List.mem_filterMap, List.mem_finRange, true_and] at hmem
        rcases hmem with ⟨k, hk⟩
        split_ifs at hk with h1 h2
        simp only [Option.some.injEq] at hk
        rw [← hk] at htarg
        subst htarg; exact hi h1
      simp only [hnot, ↓reduceDIte, hright_eval, hp, hi, ↓reduceIte, halfStepParity, Bool.xor_false]
  · have hnot : ¬ ∃ g ∈ leftHalfLayer (n := n) parity, g.targ = i := by
      rintro ⟨g, hmem, htarg⟩
      have := hl_targ g hmem
      rw [htarg] at this
      exact hp this
    simp [hnot, hright_eval, hp, halfStepParity]

/-- Each 2-layer nearest-neighbor CNOT half-step is involutive (`M² = I`). -/
theorem halfStepParity_involutive {n : ℕ} (parity : Bool) (v : Fin n → Bool) :
    halfStepParity parity (halfStepParity parity v) = v := by
  funext i
  by_cases hp : decide (i.val % 2 = 1) = parity
  · have hleft : ∀ h : 0 < i.val,
        halfStepParity parity v ⟨i.val - 1, by omega⟩ = v ⟨i.val - 1, by omega⟩ := by
      intro h
      have hne : decide ((i.val - 1) % 2 = 1) ≠ parity := by
        have hmod : (i.val - 1) % 2 = 1 ↔ i.val % 2 ≠ 1 := by omega
        cases parity <;> simp_all
      simp [halfStepParity, hne]
    have hright : ∀ h : i.val + 1 < n,
        halfStepParity parity v ⟨i.val + 1, h⟩ = v ⟨i.val + 1, h⟩ := by
      intro h
      have hne : decide ((i.val + 1) % 2 = 1) ≠ parity := by
        have hmod : (i.val + 1) % 2 = 1 ↔ i.val % 2 ≠ 1 := by omega
        cases parity <;> simp_all
      simp [halfStepParity, hne]
    conv_lhs => rw [halfStepParity]
    simp only [hp, ↓reduceIte]
    by_cases h1 : 0 < i.val <;> by_cases h2 : i.val + 1 < n
    · simp only [h1, h2, ↓reduceDIte, hleft h1, hright h2]
      rw [halfStepParity]
      simp only [hp, ↓reduceIte, h1, h2, ↓reduceDIte]
      cases v i <;> cases v ⟨i.val - 1, by omega⟩ <;> cases v ⟨i.val + 1, h2⟩ <;> rfl
    · simp only [h1, h2, ↓reduceDIte, hleft h1, Bool.xor_false]
      rw [halfStepParity]
      simp only [hp, ↓reduceIte, h1, h2, ↓reduceDIte, Bool.xor_false]
      cases v i <;> cases v ⟨i.val - 1, by omega⟩ <;> rfl
    · simp only [h1, h2, ↓reduceDIte, hright h2, Bool.xor_false]
      rw [halfStepParity]
      simp only [hp, ↓reduceIte, h1, h2, ↓reduceDIte, Bool.xor_false]
      cases v i <;> cases v ⟨i.val + 1, h2⟩ <;> rfl
    · simp [halfStepParity, hp, h1, h2]
  · simp [halfStepParity, hp]

/-- Binary inner product `q · v` in `ZMod 2`. -/
def dotZ2 {n : ℕ} (q v : Fin n → Bool) : ZMod 2 :=
  ∑ i : Fin n, bitZ2 (q i) * bitZ2 (v i)

private theorem sum_shift_adj {n : ℕ} (F : Fin n → Fin n → ZMod 2) :
    (∑ i : Fin n, if h : 0 < i.val then F i ⟨i.val - 1, by omega⟩ else 0) =
      ∑ j : Fin n, if h : j.val + 1 < n then F ⟨j.val + 1, h⟩ j else 0 := by
  have hl : (∑ i : Fin n, if h : 0 < i.val then F i ⟨i.val - 1, by omega⟩ else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < i.val),
        if h : 0 < i.val then F i ⟨i.val - 1, by omega⟩ else 0 :=
    (Finset.sum_filter_of_ne (fun i _ hne => by
      by_contra h0; exact hne (dite_eq_right h0))).symm
  have hr : (∑ j : Fin n, if h : j.val + 1 < n then F ⟨j.val + 1, h⟩ j else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val + 1 < n),
        if h : j.val + 1 < n then F ⟨j.val + 1, h⟩ j else 0 :=
    (Finset.sum_filter_of_ne (fun j _ hne => by
      by_contra h0; exact hne (dite_eq_right h0))).symm
  rw [hl, hr]
  refine Finset.sum_bij (fun i hi => ⟨i.val - 1, by
      have h := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp; omega
  · intro i1 hi1 i2 hi2 heq
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2
    have hv := congrArg Fin.val heq
    dsimp at hv
    exact Fin.ext (by omega)
  · intro j hj
    have h := (Finset.mem_filter.mp hj).2
    exact ⟨⟨j.val + 1, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos j.val⟩,
      Fin.ext rfl⟩
  · intro i hi
    have h1 : 0 < i.val := (Finset.mem_filter.mp hi).2
    have h2 : i.val - 1 + 1 < n := by omega
    rw [dite_eq_left h1, dite_eq_left h2]
    have hfi : (⟨i.val - 1 + 1, h2⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    rw [hfi]

/-- Adjoint identity for a nearest-neighbor CNOT half-step:
transposing `halfStepParity parity` simply flips the updated parity to `!parity`. -/
theorem halfStepParity_dot_adj {n : ℕ} (parity : Bool) (q v : Fin n → Bool) :
    dotZ2 q (halfStepParity parity v) = dotZ2 (halfStepParity (!parity) q) v := by
  have hbit (p : Bool) (u : Fin n → Bool) (i : Fin n) :
      bitZ2 (halfStepParity p u i) =
        bitZ2 (u i) +
          (if decide (i.val % 2 = 1) = p then
            (if h : 0 < i.val then bitZ2 (u ⟨i.val - 1, by omega⟩) else 0) +
            (if h : i.val + 1 < n then bitZ2 (u ⟨i.val + 1, h⟩) else 0)
          else 0) := by
    by_cases hp : decide (i.val % 2 = 1) = p
    · simp only [halfStepParity, hp, ↓reduceIte, bitZ2_xor]
      by_cases h1 : 0 < i.val <;> by_cases h2 : i.val + 1 < n <;>
        simp [h1, h2, bitZ2, add_assoc]
    · simp [halfStepParity, hp]
  unfold dotZ2
  simp_rw [hbit parity v, hbit (!parity) q, mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  have hsplit_lhs :
      (∑ i : Fin n, bitZ2 (q i) *
        if decide (i.val % 2 = 1) = parity then
          (if h : 0 < i.val then bitZ2 (v ⟨i.val - 1, by omega⟩) else 0) +
          (if h : i.val + 1 < n then bitZ2 (v ⟨i.val + 1, h⟩) else 0)
        else 0) =
      (∑ i : Fin n, if h : 0 < i.val then
        (if decide (i.val % 2 = 1) = parity then bitZ2 (q i) * bitZ2 (v ⟨i.val - 1, by omega⟩) else 0)
      else 0) +
      (∑ i : Fin n, if h : i.val + 1 < n then
        (if decide (i.val % 2 = 1) = parity then bitZ2 (q i) * bitZ2 (v ⟨i.val + 1, h⟩) else 0)
      else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hp : decide (i.val % 2 = 1) = parity <;>
      by_cases h1 : 0 < i.val <;> by_cases h2 : i.val + 1 < n <;> simp [hp, h1, h2, mul_add]
  have hsplit_rhs :
      (∑ j : Fin n, (if decide (j.val % 2 = 1) = !parity then
          (if h : 0 < j.val then bitZ2 (q ⟨j.val - 1, by omega⟩) else 0) +
          (if h : j.val + 1 < n then bitZ2 (q ⟨j.val + 1, h⟩) else 0)
        else 0) * bitZ2 (v j)) =
      (∑ j : Fin n, if h : 0 < j.val then
        (if decide (j.val % 2 = 1) = !parity then bitZ2 (q ⟨j.val - 1, by omega⟩) * bitZ2 (v j) else 0)
      else 0) +
      (∑ j : Fin n, if h : j.val + 1 < n then
        (if decide (j.val % 2 = 1) = !parity then bitZ2 (q ⟨j.val + 1, h⟩) * bitZ2 (v j) else 0)
      else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hp : decide (j.val % 2 = 1) = !parity <;>
      by_cases h1 : 0 < j.val <;> by_cases h2 : j.val + 1 < n <;> simp [hp, h1, h2, add_mul]
  rw [hsplit_lhs, hsplit_rhs, add_comm]
  congr 1
  · rw [← sum_shift_adj (fun a b => if decide (b.val % 2 = 1) = parity then bitZ2 (q b) * bitZ2 (v a) else 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : 0 < j.val
    · rw [dite_eq_left h, dite_eq_left h]
      have hiff : (decide ((j.val - 1) % 2 = 1) = parity) ↔ (decide (j.val % 2 = 1) = !parity) := by
        have hmod : (j.val - 1) % 2 = 1 ↔ j.val % 2 ≠ 1 := by omega
        cases parity <;> simp_all
      simp [hiff]
    · simp [h]
  · rw [sum_shift_adj (fun a b => if decide (a.val % 2 = 1) = parity then bitZ2 (q a) * bitZ2 (v b) else 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j.val + 1 < n
    · rw [dite_eq_left h, dite_eq_left h]
      have hiff : (decide ((j.val + 1) % 2 = 1) = parity) ↔ (decide (j.val % 2 = 1) = !parity) := by
        have hmod : (j.val + 1) % 2 = 1 ↔ j.val % 2 ≠ 1 := by omega
        cases parity <;> simp_all
      simp [hiff]
    · simp [h]

end NNCnotModel

section GapTranspositionNetwork

/-- Pure natural-number formula for one odd-even gap transposition step on `{0, …, n}`. -/
def gapSwapVal (n t j : ℕ) : ℕ :=
  if j % 2 = t % 2 ∧ j < n then j + 1
  else if j % 2 ≠ t % 2 ∧ 0 < j then j - 1
  else j

theorem gapSwapVal_lt {n t j : ℕ} (hj : j < n + 1) : gapSwapVal n t j < n + 1 := by
  unfold gapSwapVal
  split_ifs <;> omega

/-- One odd-even transposition step on the `n + 1` prefix-parity gap indices `{0, …, n}`:
at step `t`, adjacent pairs `(k, k + 1)` with `k % 2 = t % 2` are swapped. -/
def gapSwap {n : ℕ} (t : ℕ) (j : Fin (n + 1)) : Fin (n + 1) :=
  ⟨gapSwapVal n t j.val, gapSwapVal_lt j.isLt⟩

theorem gapSwap_involutive {n : ℕ} (t : ℕ) (j : Fin (n + 1)) :
    gapSwap t (gapSwap t j) = j := by
  apply Fin.ext
  change gapSwapVal n t (gapSwapVal n t j.val) = j.val
  have hj : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
  unfold gapSwapVal
  split_ifs <;> omega

/-- Each odd-even gap-swap step as an explicit involution in `Equiv.Perm (Fin (n + 1))`. -/
def gapSwapPerm {n : ℕ} (t : ℕ) : Equiv.Perm (Fin (n + 1)) :=
  Function.Involutive.toPerm (gapSwap t) (gapSwap_involutive t)

/-- Composition of the first `t` odd-even gap-swap steps on `Fin (n + 1)`. -/
def gapPerm {n : ℕ} : ℕ → Equiv.Perm (Fin (n + 1))
  | 0 => Equiv.refl _
  | t + 1 => (gapPerm t).trans (gapSwapPerm t)

/-- Pure natural-number closed-form reflection trajectory of gap label `a ∈ {0, …, n}`
after `t ≤ n + 1` odd-even transposition steps. -/
def gapPosVal (n t a : ℕ) : ℕ :=
  if a % 2 = 0 then
    if a + t ≤ n then a + t else 2 * n + 1 - (a + t)
  else
    if t ≤ a then a - t else t - a - 1

theorem gapPosVal_lt {n t a : ℕ} (ht : t ≤ n + 1) (ha : a ≤ n) :
    gapPosVal n t a < n + 1 := by
  unfold gapPosVal
  split_ifs <;> omega

/-- Closed-form piecewise-linear reflection trajectory of gap label `a ∈ {0, …, n}`
after `t ≤ n + 1` odd-even transposition steps (valid uniformly for odd and even `n`). -/
def gapPos (n t : ℕ) (ht : t ≤ n + 1) (a : Fin (n + 1)) : Fin (n + 1) :=
  ⟨gapPosVal n t a.val, gapPosVal_lt ht (Nat.lt_succ_iff.mp a.isLt)⟩

theorem gapPos_zero {n : ℕ} (a : Fin (n + 1)) :
    gapPos n 0 (Nat.zero_le _) a = a := by
  apply Fin.ext
  change gapPosVal n 0 a.val = a.val
  have ha : a.val ≤ n := Nat.lt_succ_iff.mp a.isLt
  unfold gapPosVal
  split_ifs <;> omega

theorem gapPos_succ {n t : ℕ} (ht : t ≤ n) (a : Fin (n + 1)) :
    gapPos n (t + 1) (by omega) a = gapSwap t (gapPos n t (by omega) a) := by
  apply Fin.ext
  change gapPosVal n (t + 1) a.val = gapSwapVal n t (gapPosVal n t a.val)
  have ha : a.val ≤ n := Nat.lt_succ_iff.mp a.isLt
  unfold gapPosVal gapSwapVal
  split_ifs <;> omega

/-- The `t`-step odd-even transposition permutation equals the closed-form trajectory `gapPos`. -/
theorem gapPerm_eq_gapPos {n t : ℕ} (ht : t ≤ n + 1) (a : Fin (n + 1)) :
    gapPerm t a = gapPos n t ht a := by
  induction t with
  | zero => exact (gapPos_zero a).symm
  | succ t ih =>
      have ht' : t ≤ n := by omega
      rw [gapPerm, Equiv.trans_apply, ih (by omega), gapPos_succ ht' a]
      rfl

/-- After `n + 1` odd-even transposition steps, the gap order is completely reversed. -/
theorem gapPerm_rev {n : ℕ} (a : Fin (n + 1)) :
    gapPerm (n + 1) a = a.rev := by
  rw [gapPerm_eq_gapPos le_rfl a]
  apply Fin.ext
  change gapPosVal n (n + 1) a.val = a.rev.val
  have ha : a.val ≤ n := Nat.lt_succ_iff.mp a.isLt
  rw [Fin.val_rev]
  unfold gapPosVal
  split_ifs <;> omega

/-- Prefix-parity label currently sitting at gap `j` after `t` odd-even transposition steps. -/
def gapLabel {n : ℕ} (t : ℕ) (j : Fin (n + 1)) : Fin (n + 1) :=
  (gapPerm t).symm j

theorem gapLabel_rev {n : ℕ} (j : Fin (n + 1)) :
    gapLabel (n + 1) j = j.rev := by
  unfold gapLabel
  rw [Equiv.symm_apply_eq, gapPerm_rev, Fin.rev_rev]

/-- Wire state after executing the first `t` alternating 2-layer nearest-neighbor CNOT
half-steps (`step s` updates wires of parity `decide (s % 2 = 0)`). -/
def lnnWireState {n : ℕ} : ℕ → (Fin n → Bool) → (Fin n → Bool)
  | 0, x => x
  | t + 1, x => halfStepParity (decide (t % 2 = 0)) (lnnWireState t x)

/-- Fundamental LNN invariant: after `t` alternating nearest-neighbor CNOT half-steps,
wire `i` carries the exact XOR of the two adjacent prefix-parity gap labels `gapLabel t i`
and `gapLabel t (i + 1)`. -/
theorem lnnWireState_eq_gapXor {n : ℕ} (t : ℕ) (x : Fin n → Bool) (i : Fin n) :
    lnnWireState t x i =
      xor (prefixParity x (gapLabel t i.castSucc)) (prefixParity x (gapLabel t i.succ)) := by
  induction t generalizing i with
  | zero =>
      simp only [lnnWireState, gapLabel, gapPerm, Equiv.refl_symm, Equiv.refl_apply]
      exact bit_from_prefixParity x i
  | succ t ih =>
      have hlabel (j : Fin (n + 1)) : gapLabel (t + 1) j = gapLabel t (gapSwap t j) := by
        simp only [gapLabel, gapPerm, Equiv.symm_trans_apply]
        rfl
      rw [lnnWireState, hlabel, hlabel]
      by_cases hp : decide (i.val % 2 = 1) = decide (t % 2 = 0)
      · -- Wire i is updated: i % 2 ≠ t % 2
        have hpar : i.val % 2 ≠ t % 2 := by
          by_cases h1 : i.val % 2 = 1 <;> by_cases h2 : t % 2 = 0 <;> simp_all
        simp only [halfStepParity, hp, ↓reduceIte]
        rw [ih i]
        -- Left gap is i.castSucc (val = i, so val % 2 ≠ t % 2)
        have hleft_gap : gapSwap t i.castSucc =
            if h : 0 < i.val then ⟨i.val - 1, by omega⟩ else i.castSucc := by
          by_cases hi : 0 < i.val
          · rw [dite_eq_left hi]
            apply Fin.ext
            change gapSwapVal n t i.val = i.val - 1
            unfold gapSwapVal
            split_ifs <;> omega
          · rw [dite_eq_right hi]
            apply Fin.ext
            change gapSwapVal n t i.val = i.val
            unfold gapSwapVal
            split_ifs <;> omega
        -- Right gap is i.succ (val = i + 1, so val % 2 = t % 2)
        have hright_gap : gapSwap t i.succ =
            if h : i.val + 1 < n then ⟨i.val + 2, by omega⟩ else i.succ := by
          by_cases hi : i.val + 1 < n
          · rw [dite_eq_left hi]
            apply Fin.ext
            change gapSwapVal n t (i.val + 1) = i.val + 2
            unfold gapSwapVal
            split_ifs <;> omega
          · rw [dite_eq_right hi]
            apply Fin.ext
            change gapSwapVal n t (i.val + 1) = i.val + 1
            unfold gapSwapVal
            split_ifs <;> omega
        rw [hleft_gap, hright_gap]
        by_cases h1 : 0 < i.val <;> by_cases h2 : i.val + 1 < n
        · simp only [h1, h2, ↓reduceDIte, ih ⟨i.val - 1, by omega⟩, ih ⟨i.val + 1, h2⟩]
          have heq1 : (⟨i.val - 1, by omega⟩ : Fin n).castSucc = (⟨i.val - 1, by omega⟩ : Fin (n + 1)) :=
            Fin.ext rfl
          have heq2 : (⟨i.val - 1, by omega⟩ : Fin n).succ = i.castSucc :=
            Fin.ext (by dsimp; omega)
          have heq3 : (⟨i.val + 1, h2⟩ : Fin n).castSucc = i.succ :=
            Fin.ext rfl
          have heq4 : (⟨i.val + 1, h2⟩ : Fin n).succ = (⟨i.val + 2, by omega⟩ : Fin (n + 1)) :=
            Fin.ext rfl
          rw [heq1, heq2, heq3, heq4]
          cases prefixParity x (gapLabel t i.castSucc) <;>
            cases prefixParity x (gapLabel t i.succ) <;>
            cases prefixParity x (gapLabel t ⟨i.val - 1, by omega⟩) <;>
            cases prefixParity x (gapLabel t ⟨i.val + 2, by omega⟩) <;> rfl
        · simp only [h1, h2, ↓reduceDIte, ih ⟨i.val - 1, by omega⟩, Bool.xor_false]
          have heq1 : (⟨i.val - 1, by omega⟩ : Fin n).castSucc = (⟨i.val - 1, by omega⟩ : Fin (n + 1)) :=
            Fin.ext rfl
          have heq2 : (⟨i.val - 1, by omega⟩ : Fin n).succ = i.castSucc :=
            Fin.ext (by dsimp; omega)
          rw [heq1, heq2]
          cases prefixParity x (gapLabel t i.castSucc) <;>
            cases prefixParity x (gapLabel t i.succ) <;>
            cases prefixParity x (gapLabel t ⟨i.val - 1, by omega⟩) <;> rfl
        · simp only [h1, h2, ↓reduceDIte, ih ⟨i.val + 1, h2⟩, Bool.xor_false]
          have heq3 : (⟨i.val + 1, h2⟩ : Fin n).castSucc = i.succ :=
            Fin.ext rfl
          have heq4 : (⟨i.val + 1, h2⟩ : Fin n).succ = (⟨i.val + 2, by omega⟩ : Fin (n + 1)) :=
            Fin.ext rfl
          rw [heq3, heq4]
          cases prefixParity x (gapLabel t i.castSucc) <;>
            cases prefixParity x (gapLabel t i.succ) <;>
            cases prefixParity x (gapLabel t ⟨i.val + 2, by omega⟩) <;> rfl
        · simp only [h1, h2, ↓reduceDIte, Bool.xor_false]
      · -- Wire i is NOT updated: i % 2 = t % 2, so gapSwap t swaps i.castSucc and i.succ!
        have hpar : i.val % 2 = t % 2 := by
          by_cases h1 : i.val % 2 = 1 <;> by_cases h2 : t % 2 = 0 <;> simp_all
        simp only [halfStepParity, hp, ↓reduceIte]
        rw [ih i]
        have hs1 : gapSwap t i.castSucc = i.succ := by
          apply Fin.ext
          change gapSwapVal n t i.val = i.val + 1
          have hi : i.val < n := i.isLt
          unfold gapSwapVal
          split_ifs <;> omega
        have hs2 : gapSwap t i.succ = i.castSucc := by
          apply Fin.ext
          change gapSwapVal n t (i.val + 1) = i.val
          unfold gapSwapVal
          split_ifs <;> omega
        rw [hs1, hs2, Bool.xor_comm]

/-- Appendix G qubit-reversal theorem (for all `n`, odd and even):
`n + 1` alternating 2-layer nearest-neighbor CNOT half-steps reverse the register. -/
theorem lnnWireState_rev {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    lnnWireState (n + 1) x i = x i.rev := by
  rw [lnnWireState_eq_gapXor, gapLabel_rev, gapLabel_rev]
  have h1 : i.castSucc.rev = i.rev.succ := by
    apply Fin.ext; simp [Fin.val_rev]; omega
  have h2 : i.succ.rev = i.rev.castSucc := by
    apply Fin.ext; simp [Fin.val_rev]
  rw [h1, h2, Bool.xor_comm, ← bit_from_prefixParity x i.rev]

/-- After `n` half-steps (`2 n` nearest-neighbor CNOT layers), the wire state differs from
qubit reversal by only the single final involutive half-step. -/
theorem lnnWireState_n_eq {n : ℕ} (x : Fin n → Bool) :
    lnnWireState n x = halfStepParity (decide (n % 2 = 0)) (fun i => x i.rev) := by
  have hrev : lnnWireState (n + 1) x = fun i => x i.rev := funext (lnnWireState_rev x)
  rw [← hrev, lnnWireState, halfStepParity_involutive]

end GapTranspositionNetwork

section ActiveSlotBijection

/-- An active phase-insertion slot `(t, k)` with `0 ≤ t ≤ n`, `0 ≤ k < n`, and
`k % 2 = t % 2`: at time slice `t` (after `t` CNOT half-steps), wire `k` carries a
unique contiguous interval parity `[a, b)`. -/
abbrev ActiveSlot (n : ℕ) := { tk : Fin (n + 1) × Fin n // tk.2.val % 2 = tk.1.val % 2 }

/-- Pure natural-number meeting time slice `t(a, b)` for `0 ≤ a < b ≤ n`. -/
def meetTimeVal (n a b : ℕ) : ℕ :=
  if a % 2 = 0 ∧ b % 2 = 1 then (b - a - 1) / 2
  else if a % 2 = 0 ∧ b % 2 = 0 then n - (a + b) / 2
  else if a % 2 = 1 ∧ b % 2 = 1 then (a + b) / 2
  else n - (b - a - 1) / 2

/-- Pure natural-number meeting wire `k(a, b)` for `0 ≤ a < b ≤ n`. -/
def meetWireVal (n a b : ℕ) : ℕ :=
  if a % 2 = 0 ∧ b % 2 = 1 then (a + b - 1) / 2
  else if a % 2 = 0 ∧ b % 2 = 0 then n - (b - a) / 2
  else if a % 2 = 1 ∧ b % 2 = 1 then (b - a) / 2 - 1
  else n - 1 - (a + b - 1) / 2

/-- Explicit 4-case meeting slot `(t, k)` where prefix gap labels `a < b` meet on wire `k`
at time slice `t ∈ {0, …, n}` (valid uniformly for odd and even `n`). -/
def meetSlot {n : ℕ} (p : GapPair n) : ActiveSlot n :=
  let a := p.val.1.val
  let b := p.val.2.val
  have ha : a ≤ n := Nat.lt_succ_iff.mp p.val.1.isLt
  have hb : b ≤ n := Nat.lt_succ_iff.mp p.val.2.isLt
  have hab : a < b := p.property
  ⟨(⟨meetTimeVal n a b, by unfold meetTimeVal; split_ifs <;> omega⟩,
    ⟨meetWireVal n a b, by unfold meetWireVal; split_ifs <;> omega⟩),
    by dsimp; unfold meetTimeVal meetWireVal; split_ifs <;> omega⟩

/-- At `meetSlot p = (t, k)`, gap labels `p.1` and `p.2` sit on the left and right of wire `k`. -/
theorem meetSlot_spec {n : ℕ} (p : GapPair n) :
    gapPerm (meetSlot p).val.1.val p.val.1 = (meetSlot p).val.2.castSucc ∧
      gapPerm (meetSlot p).val.1.val p.val.2 = (meetSlot p).val.2.succ := by
  have h1 := gapPerm_eq_gapPos (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (meetSlot p).val.1.isLt)) p.val.1
  have h2 := gapPerm_eq_gapPos (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (meetSlot p).val.1.isLt)) p.val.2
  rw [h1, h2]
  have ha : p.val.1.val ≤ n := Nat.lt_succ_iff.mp p.val.1.isLt
  have hb : p.val.2.val ≤ n := Nat.lt_succ_iff.mp p.val.2.isLt
  have hab : p.val.1.val < p.val.2.val := p.property
  constructor
  · apply Fin.ext
    change gapPosVal n (meetTimeVal n p.val.1.val p.val.2.val) p.val.1.val =
      meetWireVal n p.val.1.val p.val.2.val
    unfold gapPosVal meetTimeVal meetWireVal
    split_ifs <;> omega
  · apply Fin.ext
    change gapPosVal n (meetTimeVal n p.val.1.val p.val.2.val) p.val.2.val =
      meetWireVal n p.val.1.val p.val.2.val + 1
    unfold gapPosVal meetTimeVal meetWireVal
    split_ifs <;> omega

/-- At every active slot `tk = (t, k)`, the left gap label is strictly smaller than the
right gap label: `gapLabel t k < gapLabel t (k + 1)`. -/
theorem activeSlot_labels_lt {n : ℕ} (tk : ActiveSlot n) :
    gapLabel tk.val.1.val tk.val.2.castSucc < gapLabel tk.val.1.val tk.val.2.succ := by
  let a := gapLabel tk.val.1.val tk.val.2.castSucc
  let b := gapLabel tk.val.1.val tk.val.2.succ
  have ha_pos : gapPos n tk.val.1.val (Nat.le_succ_of_le (Nat.lt_succ_iff.mp tk.val.1.isLt)) a =
      tk.val.2.castSucc := by
    rw [← gapPerm_eq_gapPos]
    exact (gapPerm tk.val.1.val).apply_symm_apply _
  have hb_pos : gapPos n tk.val.1.val (Nat.le_succ_of_le (Nat.lt_succ_iff.mp tk.val.1.isLt)) b =
      tk.val.2.succ := by
    rw [← gapPerm_eq_gapPos]
    exact (gapPerm tk.val.1.val).apply_symm_apply _
  have ha_val : gapPosVal n tk.val.1.val a.val = tk.val.2.val := congrArg Fin.val ha_pos
  have hb_val : gapPosVal n tk.val.1.val b.val = tk.val.2.val + 1 := congrArg Fin.val hb_pos
  have hpar := tk.property
  have ht_le : tk.val.1.val ≤ n := Nat.lt_succ_iff.mp tk.val.1.isLt
  have hk_lt : tk.val.2.val < n := tk.val.2.isLt
  have ha_le : a.val ≤ n := Nat.lt_succ_iff.mp a.isLt
  have hb_le : b.val ≤ n := Nat.lt_succ_iff.mp b.isLt
  unfold gapPosVal at ha_val hb_val
  change a.val < b.val
  split_ifs at ha_val <;> split_ifs at hb_val <;> omega

/-- Inverse lookup: maps each active phase-insertion slot `(t, k)` to the unique
contiguous interval parity `GapPair n` carried by wire `k` at time slice `t`. -/
def slotToGapPair {n : ℕ} (tk : ActiveSlot n) : GapPair n :=
  ⟨(gapLabel tk.val.1.val tk.val.2.castSucc, gapLabel tk.val.1.val tk.val.2.succ),
    activeSlot_labels_lt tk⟩

/-- Appendix G Eqs. (G3)–(G5) bijection (for all `n`, odd and even):
the `n (n + 1) / 2` contiguous interval parities are in exact 1-to-1 correspondence with
the active phase-insertion slots `(t, k)` across the `n + 1` time slices `0 ≤ t ≤ n`. -/
def gapPairEquivActiveSlot (n : ℕ) : GapPair n ≃ ActiveSlot n where
  toFun := meetSlot
  invFun := slotToGapPair
  left_inv p := by
    have h := meetSlot_spec p
    apply Subtype.ext
    apply Prod.ext
    · exact (gapPerm _).symm_apply_eq.mpr h.1.symm
    · exact (gapPerm _).symm_apply_eq.mpr h.2.symm
  right_inv tk := by
    let a := gapLabel tk.val.1.val tk.val.2.castSucc
    let b := gapLabel tk.val.1.val tk.val.2.succ
    have ha_pos : gapPos n tk.val.1.val (Nat.le_succ_of_le (Nat.lt_succ_iff.mp tk.val.1.isLt)) a =
        tk.val.2.castSucc := by
      rw [← gapPerm_eq_gapPos]
      exact (gapPerm tk.val.1.val).apply_symm_apply _
    have hb_pos : gapPos n tk.val.1.val (Nat.le_succ_of_le (Nat.lt_succ_iff.mp tk.val.1.isLt)) b =
        tk.val.2.succ := by
      rw [← gapPerm_eq_gapPos]
      exact (gapPerm tk.val.1.val).apply_symm_apply _
    have ha_val : gapPosVal n tk.val.1.val a.val = tk.val.2.val := congrArg Fin.val ha_pos
    have hb_val : gapPosVal n tk.val.1.val b.val = tk.val.2.val + 1 := congrArg Fin.val hb_pos
    have hpar := tk.property
    have ht_le : tk.val.1.val ≤ n := Nat.lt_succ_iff.mp tk.val.1.isLt
    have hk_lt : tk.val.2.val < n := tk.val.2.isLt
    have ha_le : a.val ≤ n := Nat.lt_succ_iff.mp a.isLt
    have hb_le : b.val ≤ n := Nat.lt_succ_iff.mp b.isLt
    have hab : a.val < b.val := activeSlot_labels_lt tk
    have htime : meetTimeVal n a.val b.val = tk.val.1.val ∧
        meetWireVal n a.val b.val = tk.val.2.val := by
      unfold gapPosVal at ha_val hb_val
      by_cases ha0 : a.val % 2 = 0 <;> by_cases hb0 : b.val % 2 = 0
      · have ht_eq : meetTimeVal n a.val b.val = n - (a.val + b.val) / 2 := by
          unfold meetTimeVal; split_ifs <;> omega
        have hw_eq : meetWireVal n a.val b.val = n - (b.val - a.val) / 2 := by
          unfold meetWireVal; split_ifs <;> omega
        rw [ht_eq, hw_eq]
        simp only [ha0, ↓reduceIte] at ha_val
        simp only [hb0, ↓reduceIte] at hb_val
        split_ifs at ha_val <;> split_ifs at hb_val <;> constructor <;> omega
      · have ht_eq : meetTimeVal n a.val b.val = (b.val - a.val - 1) / 2 := by
          unfold meetTimeVal; split_ifs <;> omega
        have hw_eq : meetWireVal n a.val b.val = (a.val + b.val - 1) / 2 := by
          unfold meetWireVal; split_ifs <;> omega
        rw [ht_eq, hw_eq]
        simp only [ha0, ↓reduceIte] at ha_val
        simp only [hb0, ↓reduceIte] at hb_val
        split_ifs at ha_val <;> split_ifs at hb_val <;> constructor <;> omega
      · have ht_eq : meetTimeVal n a.val b.val = n - (b.val - a.val - 1) / 2 := by
          unfold meetTimeVal; split_ifs <;> omega
        have hw_eq : meetWireVal n a.val b.val = n - 1 - (a.val + b.val - 1) / 2 := by
          unfold meetWireVal; split_ifs <;> omega
        rw [ht_eq, hw_eq]
        simp only [ha0, ↓reduceIte] at ha_val
        simp only [hb0, ↓reduceIte] at hb_val
        split_ifs at ha_val <;> split_ifs at hb_val <;> constructor <;> omega
      · have ht_eq : meetTimeVal n a.val b.val = (a.val + b.val) / 2 := by
          unfold meetTimeVal; split_ifs <;> omega
        have hw_eq : meetWireVal n a.val b.val = (b.val - a.val) / 2 - 1 := by
          unfold meetWireVal; split_ifs <;> omega
        rw [ht_eq, hw_eq]
        simp only [ha0, ↓reduceIte] at ha_val
        simp only [hb0, ↓reduceIte] at hb_val
        split_ifs at ha_val <;> split_ifs at hb_val <;> constructor <;> omega
    apply Subtype.ext
    exact Prod.ext (Fin.ext htime.1) (Fin.ext htime.2)

/-- Exact active phase-slot count: `Fintype.card (ActiveSlot n) = n (n + 1) / 2`. -/
theorem activeSlot_card (n : ℕ) : Fintype.card (ActiveSlot n) = n * (n + 1) / 2 := by
  rw [← Fintype.card_congr (gapPairEquivActiveSlot n), gapPair_card_eq_mul_div]

/-- At the unique slot `meetSlot p = (t, k)`, wire `k` at time slice `t` carries the
exact interval parity `intervalParity x p`. -/
theorem lnnWireState_at_meetSlot {n : ℕ} (p : GapPair n) (x : Fin n → Bool) :
    lnnWireState (meetSlot p).val.1.val x (meetSlot p).val.2 = intervalParity x p := by
  rw [lnnWireState_eq_gapXor]
  have h := meetSlot_spec p
  have h1 : gapLabel (meetSlot p).val.1.val (meetSlot p).val.2.castSucc = p.val.1 :=
    (gapPerm _).symm_apply_eq.mpr h.1.symm
  have h2 : gapLabel (meetSlot p).val.1.val (meetSlot p).val.2.succ = p.val.2 :=
    (gapPerm _).symm_apply_eq.mpr h.2.symm
  rw [h1, h2]
  rfl

end ActiveSlotBijection

section FullLNNCircuit

/-- Merged single-qubit `ZMod 4` phase exponent placed on wire `k` at time slice `t`. -/
def slotPhaseExp {n : ℕ} (s : ComplexSeed (Fin n)) (t : Fin (n + 1)) (k : Fin n) : ZMod 4 :=
  if h : k.val % 2 = t.val % 2 then
    compileComplexSeed s (slotToGapPair ⟨(t, k), h⟩)
  else 0

/-- Diagonal single-qubit phase-gate layer `⊗_k S^{u_{t,k}}` applied at time slice `t`. -/
def phaseLayerMatrix {n : ℕ} (s : ComplexSeed (Fin n)) (t : Fin (n + 1)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun v => ∏ k : Fin n, iPow (slotPhaseExp s t k * bitZ4 (v k))

/-- 2-layer nearest-neighbor CNOT half-step matrix `U_{left} * U_{right}` for step `t`. -/
def halfStepMatrix {n : ℕ} (t : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  layerMatrix (leftHalfLayer (decide (t % 2 = 0))) *
    layerMatrix (rightHalfLayer (decide (t % 2 = 0)))

theorem halfStepMatrix_eq {n : ℕ} (t : ℕ) :
    halfStepMatrix (n := n) t =
      Matrix.of fun y x => if y = halfStepParity (decide (t % 2 = 0)) x then 1 else 0 := by
  rw [halfStepMatrix, layerMatrix_eq, layerMatrix_eq, mul_perm_matrix]
  ext y x
  simp [halfStep_layer_action]

/-- Prefix of the `2 n`-depth LNN circuit up to `m` alternating nearest-neighbor CNOT
half-steps (with `m + 1` interleaved single-qubit phase layers `t = 0, …, m`). -/
def lnnPrefixUnitary {n : ℕ} (s : ComplexSeed (Fin n)) :
    (m : ℕ) → m ≤ n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | 0, _ => phaseLayerMatrix s 0
  | m + 1, hm =>
      phaseLayerMatrix s ⟨m + 1, by omega⟩ *
        (halfStepMatrix m * lnnPrefixUnitary s m (by omega))

private theorem lnnPrefixUnitary_apply {n : ℕ} (s : ComplexSeed (Fin n))
    (m : ℕ) (hm : m ≤ n) (y x : Fin n → Bool) :
    lnnPrefixUnitary s m hm y x =
      if y = lnnWireState m x then
        ∏ t ∈ (Finset.univ.filter fun t : Fin (n + 1) => t.val ≤ m),
          ∏ k : Fin n, iPow (slotPhaseExp s t k * bitZ4 (lnnWireState t.val x k))
      else 0 := by
  induction m generalizing y with
  | zero =>
      simp only [lnnPrefixUnitary, phaseLayerMatrix, Matrix.diagonal_apply]
      have hfilt : (Finset.univ.filter fun t : Fin (n + 1) => t.val ≤ 0) = {0} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
          Fin.val_zero]
        omega
      rw [hfilt, Finset.prod_singleton]
      by_cases h : y = x
      · subst h; simp [lnnWireState]
      · simp [h, lnnWireState]
  | succ m ih =>
      rw [lnnPrefixUnitary, phaseLayerMatrix, Matrix.diagonal_mul, Matrix.mul_apply]
      have hhm : halfStepMatrix (n := n) m =
          Matrix.of fun y z => if y = halfStepParity (decide (m % 2 = 0)) z then 1 else 0 :=
        halfStepMatrix_eq m
      rw [hhm]
      have hsum : (∑ z : Fin n → Bool,
          (if y = halfStepParity (decide (m % 2 = 0)) z then (1 : ℂ) else 0) *
            lnnPrefixUnitary s m (by omega) z x) =
          if y = lnnWireState (m + 1) x then
            ∏ t ∈ (Finset.univ.filter fun t : Fin (n + 1) => t.val ≤ m),
              ∏ k : Fin n, iPow (slotPhaseExp s t k * bitZ4 (lnnWireState t.val x k))
          else 0 := by
        simp_rw [ih (by omega)]
        rw [Finset.sum_eq_single (lnnWireState m x)]
        · by_cases hy : y = halfStepParity (decide (m % 2 = 0)) (lnnWireState m x)
          · simp [lnnWireState, hy]
          · simp [lnnWireState, hy]
        · intro z _ hz
          simp [hz]
        · simp
      simp only [Matrix.of_apply]
      rw [hsum]
      have hfilt : (Finset.univ.filter fun t : Fin (n + 1) => t.val ≤ m + 1) =
          insert ⟨m + 1, by omega⟩ (Finset.univ.filter fun t : Fin (n + 1) => t.val ≤ m) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨m + 1, by omega⟩ : Fin (n + 1)) ∉
          Finset.univ.filter (fun t : Fin (n + 1) => t.val ≤ m) := by
        simp
      by_cases hy : y = lnnWireState (m + 1) x
      · subst hy
        simp only [↓reduceIte]
        rw [hfilt, Finset.prod_insert hnotmem]
      · simp [hy]

/-- Complete `2 n`-depth linear nearest-neighbor phase unitary (`n` alternating 2-layer
CNOT half-steps interleaved with `n + 1` single-qubit phase layers). -/
def lnnPhaseUnitary {n : ℕ} (s : ComplexSeed (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  lnnPrefixUnitary s n le_rfl

/-- Exact matrix action of the `2 n`-depth LNN phase unitary: it computes the exact
conjugate complex equatorial phase `(complexPhase s x)*` while mapping `|x⟩` to
`|lnnWireState n x⟩`. -/
theorem lnnPhaseUnitary_apply {n : ℕ} (s : ComplexSeed (Fin n)) (y x : Fin n → Bool) :
    lnnPhaseUnitary s y x =
      if y = lnnWireState n x then (starRingEnd ℂ) (complexPhase s x) else 0 := by
  rw [lnnPhaseUnitary, lnnPrefixUnitary_apply]
  have hall : (Finset.univ.filter fun t : Fin (n + 1) => t.val ≤ n) = Finset.univ := by
    ext t; simp [Nat.lt_succ_iff.mp t.isLt]
  rw [hall]
  split_ifs with hy
  · rw [compileComplexSeed_phase]
    rw [← Fintype.prod_prod_type']
    have hfilt : (∏ tk : Fin (n + 1) × Fin n,
        iPow (slotPhaseExp s tk.1 tk.2 * bitZ4 (lnnWireState tk.1.val x tk.2))) =
        ∏ tk : ActiveSlot n,
          iPow (compileComplexSeed s (slotToGapPair tk) *
            bitZ4 (lnnWireState tk.val.1.val x tk.val.2)) := by
      rw [← Finset.prod_filter_of_ne (p := fun tk : Fin (n + 1) × Fin n => tk.2.val % 2 = tk.1.val % 2)]
      · rw [Finset.prod_subtype (p := fun tk : Fin (n + 1) × Fin n => tk.2.val % 2 = tk.1.val % 2)
            (Finset.univ.filter fun tk : Fin (n + 1) × Fin n => tk.2.val % 2 = tk.1.val % 2)
            (by intro tk; simp)]
        refine Finset.prod_congr rfl fun tk _ => ?_
        simp [slotPhaseExp, tk.property]
      · intro tk _ hne
        by_contra hpar
        exact hne (by simp [slotPhaseExp, dite_eq_right hpar, iPow_zero])
    rw [hfilt]
    refine Fintype.prod_equiv (gapPairEquivActiveSlot n).symm _ _ fun tk => ?_
    have hslot : meetSlot (slotToGapPair tk) = tk := (gapPairEquivActiveSlot n).apply_symm_apply tk
    have hwire := lnnWireState_at_meetSlot (slotToGapPair tk) x
    rw [hslot] at hwire
    rw [hwire]
    rfl
  · rfl

/-- Full `(2 n + 2)`-depth `CZ~ = REV ∘ Diag((complexPhase s)*)` LNN unitary of Appendix G
obtained by appending the final 2-layer nearest-neighbor CNOT half-step. -/
def lnnRevUnitary {n : ℕ} (s : ComplexSeed (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  halfStepMatrix n * lnnPhaseUnitary s

/-- Appendix G `(2 n + 2)`-depth `CZ~` identity: `lnnRevUnitary s` maps `|x⟩` to
`(complexPhase s x)* |REV(x)⟩`. -/
theorem lnnRevUnitary_apply {n : ℕ} (s : ComplexSeed (Fin n)) (y x : Fin n → Bool) :
    lnnRevUnitary s y x =
      if y = (fun i => x i.rev) then (starRingEnd ℂ) (complexPhase s x) else 0 := by
  rw [lnnRevUnitary, Matrix.mul_apply, halfStepMatrix_eq]
  simp_rw [Matrix.of_apply, lnnPhaseUnitary_apply]
  rw [Finset.sum_eq_single (lnnWireState n x)]
  · simp only [↓reduceIte]
    have hrev : halfStepParity (decide (n % 2 = 0)) (lnnWireState n x) = fun i => x i.rev := by
      funext i
      exact lnnWireState_rev x i
    rw [hrev]
    split_ifs <;> simp
  · intro z _ hz
    simp [hz]
  · simp

/-- Normalized Hadamard (`Walsh`) readout layer `H^{⊗ n}`. -/
def walshLayer (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun p w =>
    ((character (Finset.univ.filter fun i => p i = true) (fun i => !(w i)) /
      Real.sqrt (Fintype.card (Fin n → Bool) : ℝ) : ℝ) : ℂ)

/-- Complete `2 n`-depth linear nearest-neighbor readout circuit `H^{⊗ n} · lnnPhaseUnitary s`:
uses strictly `2 n` nearest-neighbor CNOT layers (`n (n - 1)` CNOT gates) with no final
reversal CNOT layers. -/
def lnnReadoutCircuit {n : ℕ} (s : ComplexSeed (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  walshLayer n * lnnPhaseUnitary s

/-- Classical `O(n)` postprocessing map on `X`-basis measurement outcomes `q`:
applies the transposed final half-step XORs followed by wire reversal. -/
def lnnPostprocess {n : ℕ} (q : Fin n → Bool) (i : Fin n) : Bool :=
  halfStepParity (!(decide (n % 2 = 0))) q i.rev

/-- Explicit inverse of `lnnPostprocess` (reverse wires, then apply the same involutive XORs). -/
def lnnPostprocessInv {n : ℕ} (p : Fin n → Bool) : Fin n → Bool :=
  halfStepParity (!(decide (n % 2 = 0))) (fun i => p i.rev)

theorem lnnPostprocess_left_inv {n : ℕ} (q : Fin n → Bool) :
    lnnPostprocessInv (lnnPostprocess q) = q := by
  have h : (fun i : Fin n => lnnPostprocess q i.rev) = halfStepParity (!(decide (n % 2 = 0))) q := by
    funext i
    simp [lnnPostprocess]
  rw [lnnPostprocessInv, h, halfStepParity_involutive]

theorem lnnPostprocess_right_inv {n : ℕ} (p : Fin n → Bool) :
    lnnPostprocess (lnnPostprocessInv p) = p := by
  funext i
  simp [lnnPostprocess, lnnPostprocessInv, halfStepParity_involutive]

theorem lnnPostprocess_bijective {n : ℕ} : Function.Bijective (lnnPostprocess (n := n)) :=
  Function.bijective_iff_has_inverse.mpr ⟨lnnPostprocessInv, lnnPostprocess_left_inv, lnnPostprocess_right_inv⟩

private theorem character_eq_z2_sign {n : ℕ} (p w : Fin n → Bool) :
    character (Finset.univ.filter fun i => p i = true) (fun i => !(w i)) =
      if dotZ2 p w = 1 then (-1 : ℝ) else 1 := by
  have hprod : character (Finset.univ.filter fun i => p i = true) (fun i => !(w i)) =
      ∏ i : Fin n, if bitZ2 (p i) * bitZ2 (w i) = 1 then (-1 : ℝ) else 1 := by
    simp only [character, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases p i <;> cases w i <;> simp [boolSign, bitZ2]
  rw [hprod]
  have hgen : ∀ (S : Finset (Fin n)) (f : Fin n → ZMod 2),
      (∏ i ∈ S, if f i = 1 then (-1 : ℝ) else 1) = if (∑ i ∈ S, f i) = 1 then (-1 : ℝ) else 1 := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
        have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
          fin_cases z
          · exact Or.inl rfl
          · exact Or.inr rfl
        have h01 : (0 : ZMod 2) ≠ 1 := by decide
        have h11 : (1 + 1 : ZMod 2) = 0 := by decide
        rcases hz (f a) with hfa | hfa <;> rcases hz (∑ i ∈ s, f i) with hs | hs
        · simp [hfa, hs, h01]
        · simp [hfa, hs, h01]
        · simp [hfa, hs, h01]
        · simp [hfa, hs, h11, h01]
  exact hgen Finset.univ (fun i => bitZ2 (p i) * bitZ2 (w i))

private theorem dotZ2_rev {n : ℕ} (u v : Fin n → Bool) :
    dotZ2 u (fun i => v i.rev) = dotZ2 (fun i => u i.rev) v := by
  unfold dotZ2
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp [Fin.revPerm]

/-- Appendix G & Theorem 3 exact circuit equivalence:
every matrix row `q` of the `2 n`-depth LNN readout circuit equals row `lnnPostprocess q`
of the ideal all-to-all complex equatorial readout circuit `complexCircuit s`. -/
theorem lnnReadoutCircuit_eq_complexCircuit {n : ℕ}
    (s : ComplexSeed (Fin n)) (q x : Fin n → Bool) :
    lnnReadoutCircuit s q x = complexCircuit s (lnnPostprocess q) x := by
  rw [lnnReadoutCircuit, Matrix.mul_apply]
  simp_rw [lnnPhaseUnitary_apply]
  rw [Finset.sum_eq_single (lnnWireState n x)]
  · simp only [↓reduceIte, walshLayer, complexCircuit, Matrix.mul_diagonal, Matrix.of_apply]
    congr 1
    have hdot : dotZ2 q (lnnWireState n x) = dotZ2 (lnnPostprocess q) x := by
      rw [lnnWireState_n_eq, halfStepParity_dot_adj, dotZ2_rev]
      rfl
    rw [character_eq_z2_sign, character_eq_z2_sign, hdot]
  · intro z _ hz
    simp [hz]
  · simp

/-- Conditional Born probability of observing bitstring `q` on the `2 n`-depth LNN circuit
equals the ideal equatorial conditional Born probability of `lnnPostprocess q`. -/
theorem lnnReadout_born_prob {n : ℕ} (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (s : ComplexSeed (Fin n)) (q : Fin n → Bool) :
    ((lnnReadoutCircuit s * ρ * (lnnReadoutCircuit s)ᴴ) q q).re =
      complexReadoutProb ρ s (lnnPostprocess q) := by
  rw [complex_readout_diagonal]
  apply congrArg Complex.re
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, lnnReadoutCircuit_eq_complexCircuit]

/-- Theorem 3 & Appendix G (ESPOVM): uniform seed sampling, the `2 n`-depth LNN circuit,
and `O(n)` classical XOR-and-reversal postprocessing realize the exact ESPOVM Born law
`complexLabelLaw ρ hρ ht` for every complex density matrix `ρ`. -/
theorem lnn_esPovm_born_law {n : ℕ} (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (target : ComplexSeed (Fin n)) :
    (complexLabelLaw ρ hρ ht).prob target =
      ∑ q : Fin n → Bool, ∑ s : ComplexSeed (Fin n),
        if foldComplex s (lnnPostprocess q) = target then
          ((lnnReadoutCircuit s * ρ * (lnnReadoutCircuit s)ᴴ) q q).re /
            (Fintype.card (ComplexSeed (Fin n)) : ℝ)
        else 0 := by
  rw [complex_law_from_circuit]
  have hbij : Equiv.ofBijective (lnnPostprocess (n := n)) lnnPostprocess_bijective =
      Equiv.ofBijective (lnnPostprocess (n := n)) lnnPostprocess_bijective := rfl
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    Equiv.ofBijective (lnnPostprocess (n := n)) lnnPostprocess_bijective
  symm
  refine Fintype.sum_equiv e _ _ fun q => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  have heq : e q = lnnPostprocess q := rfl
  rw [heq, lnnReadout_born_prob]
  rfl

/-- Theorem 3 & Appendix G (RESPOVM): with low bits zero (`realSetting s`), the same
`2 n`-depth LNN circuit and classical postprocessing realize the exact physical RESPOVM
Born distribution for every complex density matrix `ρ`. -/
theorem lnn_resPovm_born_law {n : ℕ} (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (target : PhaseCoefficients (Fin n) → Bool) :
    let law := equatLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht)
    (∑ q : Fin n → Bool, ∑ s : PhaseCoefficients (Fin n) → Bool,
      if foldPhase s (lnnPostprocess q) = target then
        ((lnnReadoutCircuit (realSetting s) * ρ *
          (lnnReadoutCircuit (realSetting s))ᴴ) q q).re /
            (Fintype.card (PhaseCoefficients (Fin n) → Bool) : ℝ)
      else 0) =
      law.prob (liftPhase target false) + law.prob (liftPhase target true) := by
  intro law
  rw [← real_scheduled_born ρ hρ ht target]
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    Equiv.ofBijective (lnnPostprocess (n := n)) lnnPostprocess_bijective
  refine Fintype.sum_equiv e _ _ fun q => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  have heq : e q = lnnPostprocess q := rfl
  rw [heq, lnnReadout_born_prob, complex_readout_diagonal, ← schedule_matrix_eq]

/-- Total nearest-neighbor CNOT layer list of the `2 n`-depth LNN circuit (`n` alternating
2-layer half-steps). -/
def lnnCnotLayers (n : ℕ) : List (NNCnotLayer n) :=
  (List.range n).flatMap fun t =>
    [rightHalfLayer (decide (t % 2 = 0)), leftHalfLayer (decide (t % 2 = 0))]

/-- Exact nearest-neighbor two-qubit gate depth of `lnnCnotLayers n`: `2 * n`. -/
theorem lnnCnotLayers_depth (n : ℕ) : (lnnCnotLayers n).length = 2 * n := by
  unfold lnnCnotLayers
  rw [List.length_flatMap]
  have h : ((List.range n).map fun t =>
      ([rightHalfLayer (n := n) (decide (t % 2 = 0)),
        leftHalfLayer (n := n) (decide (t % 2 = 0))]).length) = List.replicate n 2 := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  rw [h, List.sum_replicate, smul_eq_mul, mul_comm]

/-- Every layer in `lnnCnotLayers n` consists of wire-disjoint nearest-neighbor CNOTs. -/
theorem lnnCnotLayers_all_disjoint (n : ℕ) :
    ∀ L ∈ lnnCnotLayers n, LayerDisjoint L := by
  intro L hL
  simp only [lnnCnotLayers, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hL
  rcases hL with ⟨t, _, rfl | rfl⟩
  · exact rightHalfLayer_disjoint _
  · exact leftHalfLayer_disjoint _

/-- Exact nearest-neighbor CNOT gate count of the `2 n`-depth LNN circuit: `n * (n - 1) ≤ n²`. -/
theorem lnnCnotLayers_gate_count (n : ℕ) :
    ((lnnCnotLayers n).map List.length).sum = n * (n - 1) ∧
      ((lnnCnotLayers n).map List.length).sum ≤ n ^ 2 := by
  have hflat : ∀ (l : List ℕ) (f : ℕ → List (NNCnotLayer n)),
      ((l.flatMap f).map List.length).sum =
        (l.map fun t => ((f t).map List.length).sum).sum := by
    intro l f
    induction l with
    | nil => simp
    | cons a ls ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
  have hsum : ((lnnCnotLayers n).map List.length).sum = n * (n - 1) := by
    unfold lnnCnotLayers
    rw [hflat]
    have h : ((List.range n).map fun t =>
        ((([rightHalfLayer (n := n) (decide (t % 2 = 0)),
          leftHalfLayer (n := n) (decide (t % 2 = 0))]).map List.length).sum)) =
        List.replicate n (n - 1) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp [halfStep_gate_count]
    rw [h, List.sum_replicate, smul_eq_mul]
  refine ⟨hsum, ?_⟩
  rw [hsum, sq]
  exact Nat.mul_le_mul_left n (Nat.sub_le n 1)

/-- Theorem 3 & Appendix C/G combined resource ledger for `(R)ESPOVM` on an LNN architecture:
depth `2 n` disjoint NN CNOT layers, `n (n - 1) ≤ n²` NN CNOT gates, `n (n + 1) / 2`
precomputed phase-table slots, and `≤ n + 6 * choose(n, 2) ≤ 3 n²` classical compilation updates. -/
theorem theorem3_lnn_resource_ledger {n : ℕ} (s : ComplexSeed (Fin n)) :
    (lnnCnotLayers n).length = 2 * n ∧
      (∀ L ∈ lnnCnotLayers n, LayerDisjoint L) ∧
      ((lnnCnotLayers n).map List.length).sum = n * (n - 1) ∧
      ((lnnCnotLayers n).map List.length).sum ≤ n ^ 2 ∧
      Fintype.card (ActiveSlot n) = n * (n + 1) / 2 ∧
      compileSlotUpdates s ≤ 3 * n ^ 2 :=
  ⟨lnnCnotLayers_depth n, lnnCnotLayers_all_disjoint n,
    (lnnCnotLayers_gate_count n).1, (lnnCnotLayers_gate_count n).2,
    activeSlot_card n, compile_updates_quadratic s⟩

end FullLNNCircuit

end QatlibClassicalShadows.Papers.EquatStabSh25.LinearNNCircuit

