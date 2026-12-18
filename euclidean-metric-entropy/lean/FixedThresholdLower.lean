import FixedTransfer
import GridMeasure

namespace CriticalEntropy
theorem fixed_threshold_lower {d k : ℕ} (hd : 0 < d) {ε : ℝ}
    (he : 0 < ε) (he1 : ε < 1)
    (h : ∃ z : Fin k → BlockL2Center d, ∀ f ∈ thresholdClass d, ∃ j,
      blockL2Sq f (z j) ≤ (1/2+ε)^2) :
    (ε⁻¹ / (17*Real.exp (5/2)))^d ≤ (k:ℝ) := by
  apply fixed_lower_of_block_embeddings he he1 (thresholdClass d) blockL2Sq _ h
  intro m hm
  have hmp : 0 < m := by omega
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hmp
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  let a : ℝ := (1-1/(m:ℝ))/2
  have ha : 0 ≤ a := by
    have hh : 1/(m:ℝ) ≤ 1 := (div_le_one hm0).2 (by linarith)
    dsimp [a]
    linarith
  have ha' : a < 1/2 := by dsimp [a]; linarith [one_div_pos.mpr hm0]
  refine ⟨gridStep hmp,gridMean,fun v hv => ⟨gridStep_mem_threshold hmp ha ha' hv,?_⟩⟩
  exact gridMean_contracts hd hmp v

#print axioms fixed_threshold_lower
end CriticalEntropy
