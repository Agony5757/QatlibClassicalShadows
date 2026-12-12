module

import QatlibClassicalShadows.Papers.EquatStabSh25.PhaseParityCompile
import QatlibClassicalShadows.Papers.EquatStabSh25.LinearNNCircuit
import QatlibClassicalShadows.Papers.EquatStabSh25.StateInjectionNoise
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped BigOperators ComplexOrder
open Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QatlibClassicalShadows.Papers.EquatStabSh25.ComplexReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.LinearNNCircuit
open QatlibClassicalShadows.Papers.EquatStabSh25.PhaseParityCompile
open QatlibClassicalShadows.Papers.EquatStabSh25.ReadoutParity
open QatlibClassicalShadows.Papers.EquatStabSh25.RealMatrixProtocol
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseLaw
open QatlibClassicalShadows.Papers.EquatStabSh25.RealPhaseReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.RealStateReduction
open QatlibClassicalShadows.Papers.EquatStabSh25.ScheduledReadout
open QatlibClassicalShadows.Papers.EquatStabSh25.StateInjectionNoise

namespace LNNConsumer

/-- Three-qubit (odd `n = 3`) LNN compilation, readout equivalence, ESPOVM/RESPOVM Born
laws, and Theorem 3 concrete resource ledger (depth 6, 6 NN CNOTs, 6 phase slots, `≤ 27`
compilation updates). -/
theorem odd_three_qubit_lnn (ρ : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (s : ComplexSeed (Fin 3)) (r : PhaseCoefficients (Fin 3) → Bool)
    (q x : Fin 3 → Bool) :
    lnnReadoutCircuit s q x = complexCircuit s (lnnPostprocess q) x ∧
      ((complexLabelLaw ρ hρ ht).prob s =
        ∑ q' : Fin 3 → Bool, ∑ s' : ComplexSeed (Fin 3),
          if foldComplex s' (lnnPostprocess q') = s then
            ((lnnReadoutCircuit s' * ρ * (lnnReadoutCircuit s')ᴴ) q' q').re /
              (Fintype.card (ComplexSeed (Fin 3)) : ℝ)
          else 0) ∧
      ((∑ q' : Fin 3 → Bool, ∑ r' : PhaseCoefficients (Fin 3) → Bool,
        if foldPhase r' (lnnPostprocess q') = r then
          ((lnnReadoutCircuit (realSetting r') * ρ *
            (lnnReadoutCircuit (realSetting r'))ᴴ) q' q').re /
              (Fintype.card (PhaseCoefficients (Fin 3) → Bool) : ℝ)
        else 0) =
        (equatLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht)).prob (liftPhase r false) +
          (equatLaw (realPart ρ) (real_part_psd ρ hρ) (real_part_trace ρ ht)).prob (liftPhase r true)) ∧
      (lnnCnotLayers 3).length = 6 ∧
      (∀ L ∈ lnnCnotLayers 3, LayerDisjoint L) ∧
      ((lnnCnotLayers 3).map List.length).sum = 6 ∧
      Fintype.card (ActiveSlot 3) = 6 ∧
      compileSlotUpdates s ≤ 27 := by
  have hledger := theorem3_lnn_resource_ledger s
  exact ⟨lnnReadoutCircuit_eq_complexCircuit s q x,
    lnn_esPovm_born_law ρ hρ ht s,
    lnn_resPovm_born_law ρ hρ ht r,
    hledger.1, hledger.2.1, hledger.2.2.1, hledger.2.2.2.2.1, hledger.2.2.2.2.2⟩

/-- Four-qubit (even `n = 4`) LNN compilation, readout equivalence, and Theorem 3 concrete
resource ledger (depth 8, 12 NN CNOTs, 10 phase slots, `≤ 48` compilation updates). -/
theorem even_four_qubit_lnn (ρ : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (s : ComplexSeed (Fin 4)) (q x : Fin 4 → Bool) :
    lnnReadoutCircuit s q x = complexCircuit s (lnnPostprocess q) x ∧
      ((complexLabelLaw ρ hρ ht).prob s =
        ∑ q' : Fin 4 → Bool, ∑ s' : ComplexSeed (Fin 4),
          if foldComplex s' (lnnPostprocess q') = s then
            ((lnnReadoutCircuit s' * ρ * (lnnReadoutCircuit s')ᴴ) q' q').re /
              (Fintype.card (ComplexSeed (Fin 4)) : ℝ)
          else 0) ∧
      (lnnCnotLayers 4).length = 8 ∧
      (∀ L ∈ lnnCnotLayers 4, LayerDisjoint L) ∧
      ((lnnCnotLayers 4).map List.length).sum = 12 ∧
      Fintype.card (ActiveSlot 4) = 10 ∧
      compileSlotUpdates s ≤ 48 := by
  have hledger := theorem3_lnn_resource_ledger s
  exact ⟨lnnReadoutCircuit_eq_complexCircuit s q x,
    lnn_esPovm_born_law ρ hρ ht s,
    hledger.1, hledger.2.1, hledger.2.2.1, hledger.2.2.2.2.1, hledger.2.2.2.2.2⟩

/-- Fig. 5(a) two-storey CZ state-injection consumer: ideal CZ recovery, `X ⊗ Z` stabilizer
error cancellation, exact `4 / 5` dephasing reduction at `η = 1 / 20`, and weight-preserving
`Z` dephasing commutation through a 3-qubit equatorial circuit. -/
theorem state_injection_noise_consumer
    (ρ2 : Matrix TwoQubit TwoQubit ℂ)
    (ρ3 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
    (s : ComplexSeed (Fin 3)) (e p : Fin 3 → Bool) :
    injectionChannel false false false false ρ2 = cz2 * ρ2 * cz2ᴴ ∧
      injectionChannel true false false true ρ2 = cz2 * ρ2 * cz2ᴴ ∧
      1 - inducedDephasingProb (depolarizing2Dist (1 / 20) (by norm_num) (by norm_num))
          (false, false) = 1 / 25 ∧
      noisyInjectionChannel (depolarizing2Dist (1 / 20) (by norm_num) (by norm_num)) ρ2 =
        ∑ ab : TwoQubit,
          (inducedDephasingProb (depolarizing2Dist (1 / 20) (by norm_num) (by norm_num)) ab : ℂ) •
            (dephasing2 ab.1 ab.2 * (cz2 * ρ2 * cz2ᴴ) * (dephasing2 ab.1 ab.2)ᴴ) ∧
      ((complexCircuit s * (zErrorMatrix e * ρ3 * (zErrorMatrix e)ᴴ) * (complexCircuit s)ᴴ) p p).re =
        complexReadoutProb ρ3 s (flipped p e) := by
  have hdep := depolarizing2_induced_dephasing (1 / 20) (by norm_num) (by norm_num)
  refine ⟨injectionChannel_ideal ρ2,
    injectionChannel_stabilizer_noiseless true false false true rfl rfl ρ2,
    ?_,
    noisyInjectionChannel_eq_dephasing _ ρ2,
    zError_readout_prob ρ3 s e p⟩
  rw [hdep.2.1]
  norm_num

end LNNConsumer
