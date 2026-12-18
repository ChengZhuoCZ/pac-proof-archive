import HighMassProof
import GapEnergyProof
import VarianceStabilityProof
import CenterCountingMain
import MassToCover
import CoverNumberUpper
import FiniteMatching
import FixedThresholdMatching
import ThresholdL2WellDefined
import MatchingEntropy
import Sharpness
import OptimalConstant

namespace CriticalEntropy

theorem variance_stability_at_unit_gap : VarianceStabilityTarget :=
  stability_from_gap gap_energy_bound

theorem high_mass_at_critical_scale : HighMassTarget :=
  high_mass_from_stability_centers variance_stability_at_unit_gap CenterCount.center_counting

theorem integer_cover_at_critical_scale : IntegerCoverTarget :=
  integerCover_of_highMass high_mass_at_critical_scale

theorem single_log_upper : SingleLogTarget :=
  singleLog_of_integerCover integer_cover_at_critical_scale

theorem critical_cover_numbers :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
      ∀ (V : Set (Fin n → ℝ)), V.Nonempty → V ⊆ Cube n →
      ∀ (γ ε : ℝ), 0 < γ → γ ≤ 2 → 0 < ε → ε < 1 →
      ∀ isOpen : Bool,
        let N := finiteCoverNumber V (γ/2+ε) isOpen
        0 < N ∧ Covers V (γ/2+ε) N isOpen ∧
        Real.log (N:ℝ) ≤ C*(fatDim V γ:ℝ)*Real.log (Real.exp 1/ε) :=
  cover_numbers_at_critical_scale single_log_upper

theorem Cstar_ge_two : 2 ≤ Cstar :=
  critical_Cstar_ge_two single_log_upper

end CriticalEntropy

#print axioms CriticalEntropy.gap_energy_bound
#print axioms CriticalEntropy.variance_stability_at_unit_gap
#print axioms CenterCount.center_counting
#print axioms CriticalEntropy.high_mass_at_critical_scale
#print axioms CriticalEntropy.integerCover_of_highMass
#print axioms CriticalEntropy.integer_cover_at_critical_scale
#print axioms CriticalEntropy.single_log_upper
#print axioms CriticalEntropy.critical_cover_numbers
#print axioms CriticalEntropy.Cstar_ge_two
#print axioms CriticalEntropy.geometric_kernel
#print axioms CriticalEntropy.blockSwitch_closed_cover_lower
#print axioms CriticalEntropy.fixed_lower_of_block_embeddings
#print axioms CriticalEntropy.fixed_threshold_lower
#print axioms CriticalEntropy.fixed_scale_finite_matching_at_paper_constant
#print axioms CriticalEntropy.fixed_scale_finite_matching
#print axioms CriticalEntropy.fixed_scale_entropy_remainder
#print axioms CriticalEntropy.fixed_threshold_matching
#print axioms CriticalEntropy.leastChainCover_exact
#print axioms CriticalEntropy.binary_chain_constant_ge_two
#print axioms CriticalEntropy.threshold_blockL2_integrable
