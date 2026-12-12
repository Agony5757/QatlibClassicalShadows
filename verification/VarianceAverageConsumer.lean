module

import QatlibClassicalShadows.Papers.EquatStabSh25.SampleMeanError
import QatlibClassicalShadows.Papers.EquatStabSh25.ThirdMomentBounds
import QatlibClassicalShadows.Papers.EquatStabSh25.PureStateAverage

set_option autoImplicit false

open scoped Classical ComplexOrder
open Filter Matrix Topology
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexProtocol
open QatlibClassicalShadows.Papers.EquatStabSh25.PureStateAverage
open QatlibClassicalShadows.Papers.EquatStabSh25.QuadraticMatrix
open QatlibClassicalShadows.Papers.EquatStabSh25.RealMatrixProtocol
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
open QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction
open QatlibClassicalShadows.Papers.EquatStabSh25.SampleMeanError
open QatlibClassicalShadows.Papers.EquatStabSh25.ThirdMomentBounds

namespace VarianceAverageConsumer

/-- On one qubit (`Unit → Bool`, `d = 2`), evaluating the concrete Pauli 6-state complex 2-design
and octagonal 4-state real 2-design recovers exact finite-dimensional joint average variances
`1/6` (RESPOVM), `7/24` (ESPOVM real targets), `1/3` (ESPOVM complex targets), and `2/3` (Clifford). -/
theorem one_qubit_exact_design_averages :
    octagonRealDesign.law.expect (fun t =>
      pauliSixStateDesign.law.expect (fun s =>
        ((equatLaw (realPart (pauliSixStateDesign.state s))
            (real_part_psd _ (pauliSixStateDesign.state_psd s))
            (real_part_trace _ (pauliSixStateDesign.state_trace s))).independentPair
          (diagLaw (realPart (pauliSixStateDesign.state s))
            (real_part_psd _ (pauliSixStateDesign.state_psd s))
            (real_part_trace _ (pauliSixStateDesign.state_trace s)))).variance
          (matrixScore (octagonRealDesign.state t)))) = 1 / 6 ∧
    octagonRealDesign.law.expect (fun t =>
      pauliSixStateDesign.law.expect (fun s =>
        (complexPair (pauliSixStateDesign.state s)
          (pauliSixStateDesign.state_psd s)
          (pauliSixStateDesign.state_trace s)).variance
          (complexScore (complexify (octagonRealDesign.state t))))) = 7 / 24 ∧
    pauliSixStateDesign.law.expect (fun t =>
      pauliSixStateDesign.law.expect (fun s =>
        (complexPair (pauliSixStateDesign.state s)
          (pauliSixStateDesign.state_psd s)
          (pauliSixStateDesign.state_trace s)).variance
          (complexScore (pauliSixStateDesign.state t)))) = 1 / 3 ∧
    pauliSixStateDesign.law.expect (fun t =>
      pauliSixStateDesign.law.expect (fun s =>
        cliffordVariance (pauliSixStateDesign.state s) (pauliSixStateDesign.state t))) = 2 / 3 := by
  have h1 := resPovm_joint_average_variance pauliSixStateDesign octagonRealDesign
  have h2 := esPovm_real_joint_average_variance pauliSixStateDesign octagonRealDesign
  have h3 := esPovm_complex_joint_average_variance pauliSixStateDesign pauliSixStateDesign
  have h4 := clifford_joint_average_variance pauliSixStateDesign pauliSixStateDesign
  simp only [resPovmAvgVar, esPovmRealAvgVar, esPovmComplexAvgVar, cliffordAvgVar,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_unit, pow_one, Nat.cast_ofNat] at h1 h2 h3 h4
  exact ⟨by norm_num at h1; exact h1, by norm_num at h2; exact h2,
    by norm_num at h3; exact h3, by norm_num at h4; exact h4⟩

/-- On one qubit, `k = 5` paired trials (`10` copies) scale the joint average MSEs by `1/5`. -/
theorem one_qubit_five_trial_average_mse :
    octagonRealDesign.law.expect (fun t =>
      pauliSixStateDesign.law.expect (fun s =>
        pairedSampleMSE
          ((equatLaw (realPart (pauliSixStateDesign.state s))
              (real_part_psd _ (pauliSixStateDesign.state_psd s))
              (real_part_trace _ (pauliSixStateDesign.state_trace s))).independentPair
            (diagLaw (realPart (pauliSixStateDesign.state s))
              (real_part_psd _ (pauliSixStateDesign.state_psd s))
              (real_part_trace _ (pauliSixStateDesign.state_trace s))))
          (matrixScore (octagonRealDesign.state t))
          ((pauliSixStateDesign.state s * complexify (octagonRealDesign.state t)).trace.re) 5)) =
      1 / 30 ∧
    pauliSixStateDesign.law.expect (fun t =>
      pauliSixStateDesign.law.expect (fun s =>
        pairedSampleMSE
          (complexPair (pauliSixStateDesign.state s)
            (pauliSixStateDesign.state_psd s)
            (pauliSixStateDesign.state_trace s))
          (complexScore (pauliSixStateDesign.state t))
          ((pauliSixStateDesign.state s * pauliSixStateDesign.state t).trace.re) 5)) = 1 / 15 := by
  have h1 := resPovm_joint_average_mse pauliSixStateDesign octagonRealDesign (by decide : 0 < 5)
  have h2 := esPovm_complex_joint_average_mse pauliSixStateDesign pauliSixStateDesign
    (by decide : 0 < 5)
  simp only [resPovmAvgVar, esPovmComplexAvgVar, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_unit, pow_one, Nat.cast_ofNat] at h1 h2
  exact ⟨by norm_num at h1; exact h1, by norm_num at h2; exact h2⟩

/-- On two qubits, Lemma 3 bounds, refined ESPOVM variance constant `15`, and RESPOVM
equatorial second-moment bound `13` all apply to any density matrix and traceless observable. -/
theorem two_qubit_refined_variance_bounds
    (ρ O : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hO : O.IsHermitian) (hz : O.trace = 0)
    (R : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℝ) (hR : ∀ i j, R j i = R i j) (hzR : R.trace = 0) :
    ‖(opC1 (Fin 2 → Bool) * tensor3 ρ O O).trace‖ ≤ (O * O).trace.re ∧
    ‖(opC2 (Fin 2 → Bool) * tensor3 ρ O O).trace‖ ≤ 7 * (O * O).trace.re ∧
    ‖(opC3 (Fin 2 → Bool) * tensor3 ρ O O).trace‖ ≤ 6 * (O * O).trace.re ∧
    ‖(opC4 (Fin 2 → Bool) * tensor3 ρ O O).trace‖ ≤ 3 * (O * O).trace.re ∧
    ‖(opC5 (Fin 2 → Bool) * tensor3 ρ O O).trace‖ ≤ 7 * (O * O).trace.re ∧
    (complexPair ρ hρ ht).variance (complexScore O) ≤
      15 * (complexCenter O * complexCenter O).trace.re ∧
    (equatLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht)).expect
        (fun s => (quad R (phaseBits s) / 2) ^ 2) ≤ 13 * (R * R).trace :=
  ⟨lemma3_bound_C1 ρ O hρ ht hO, lemma3_bound_C2 ρ O hρ ht hO hz,
    lemma3_bound_C3 ρ O hρ ht hO, lemma3_bound_C4 ρ O hρ ht hO hz,
    lemma3_bound_C5 ρ O hρ ht hO hz, complex_variance_le_15 ρ O hρ ht hO,
    (real_eq_second_moment_le_13 ρ hρ ht R hR hzR).2⟩

/-- State-observable centered energy bound and sample-mean MSE on one qubit. -/
theorem one_qubit_state_energy_and_mse
    (ρ σ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
    (hρ : ρ.PosSemidef) (htρ : ρ.trace = 1) (hσ : σ.PosSemidef) (htσ : σ.trace = 1)
    {k : ℕ} (hk : 0 < k) :
    (complexCenter σ * complexCenter σ).trace.re ≤ 1 ∧
    pairedSampleMSE (complexPair ρ hρ htρ) (complexScore σ) ((ρ * σ).trace.re) k =
      (complexPair ρ hρ htρ).variance (complexScore σ) / (k : ℝ) :=
  ⟨(state_centered_energy_le_one σ hσ htσ).2.2,
    (complex_sample_mean_mse ρ σ hρ htρ hσ.isHermitian hk).2.2⟩

/-- Asymptotic Lemma 4 limits (`1/2`, `1`, `1`, ratio `1/2`), finite ordering at `n = 4`,
and Theorem 2(ii)–(iii) copy-complexity prefactors (`136`, `68`). -/
theorem asymptotic_variance_and_copy_limits :
    Tendsto (fun n : ℕ => resPovmAvgVar ((2 : ℝ) ^ n)) atTop (nhds (1 / 2)) ∧
    Tendsto (fun n : ℕ => esPovmComplexAvgVar ((2 : ℝ) ^ n)) atTop (nhds 1) ∧
    Tendsto (fun n : ℕ => cliffordAvgVar ((2 : ℝ) ^ n)) atTop (nhds 1) ∧
    Tendsto (fun n : ℕ => resPovmAvgVar ((2 : ℝ) ^ n) / cliffordAvgVar ((2 : ℝ) ^ n))
      atTop (nhds (1 / 2)) ∧
    resPovmAvgVar ((2 : ℝ) ^ 4) < cliffordAvgVar ((2 : ℝ) ^ 4) ∧
    Tendsto (fun n : ℕ => 2 * 68 * esPovmComplexAvgVar ((2 : ℝ) ^ n)) atTop (nhds 136) ∧
    Tendsto (fun n : ℕ => 2 * 68 * resPovmAvgVar ((2 : ℝ) ^ n)) atTop (nhds 68) :=
  ⟨lemma4_resPovm_tendsto, lemma4_esPovm_complex_tendsto, lemma4_clifford_tendsto,
    lemma4_resPovm_half_ratio.2, (lemma4_finite_ordering (by decide : 1 ≤ 4)).2.2,
    theorem2_ii_iii_asymptotics.1, theorem2_ii_iii_asymptotics.2.2.1⟩

end VarianceAverageConsumer
