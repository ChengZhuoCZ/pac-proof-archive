import FixedThresholdLower
import FixedThresholdUpper

namespace CriticalEntropy

theorem fixed_threshold_matching {d : ℕ} (hd : 0 < d) :
    (∀ I : Finset (ThresholdDomain d), UnitShatters (thresholdClass d) I → I.card ≤ d) ∧
    (∃ I : Finset (ThresholdDomain d), I.card = d ∧ UnitShatters (thresholdClass d) I) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      (∀ k : ℕ, (∃ z : Fin k → BlockL2Center d, ∀ f ∈ thresholdClass d, ∃ j,
        blockL2Sq f (z j) ≤ (1/2+ε)^2) →
        (ε⁻¹ / (17*Real.exp (5/2)))^d ≤ (k:ℝ)) ∧
      (∃ z : Fin (⌈ε⁻¹⌉₊^d) → BlockL2Center d, ∀ f ∈ thresholdClass d, ∃ j,
        blockL2Sq f (z j) < (1/2+ε)^2) := by
  exact ⟨fun _ => thresholdClass_shattered_card, thresholdClass_shattered_exists d,
    fun ε he he1 => ⟨fun _ => fixed_threshold_lower hd he he1, fixed_threshold_upper hd he he1⟩⟩

#print axioms fixed_threshold_matching
end CriticalEntropy
