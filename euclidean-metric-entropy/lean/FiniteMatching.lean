import FiniteLower
import FiniteUpper

namespace CriticalEntropy

/-- A single finite set for each pair of dimensions works simultaneously at all epsilon. -/
theorem fixed_scale_finite_matching_at_paper_constant :
    ∀ d m : ℕ, 0 < d → 2 ≤ m →
    ∃ V : Set (Fin (d*m) → ℝ), V.Finite ∧ V ⊆ Cube (d*m) ∧ fatDim V 1 = d ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        (∀ k : ℕ, Covers V (1/2+ε) k false → (min (m:ℝ) ε⁻¹ / (17*Real.exp (5/2)))^d ≤ (k:ℝ)) ∧
        (∃ k : ℕ, Covers V (1/2+ε) k true ∧ (k:ℝ) ≤ (1+min (m:ℝ) ε⁻¹)^d) := by
  intro d m hd hm
  let a : ℝ := (1-1/(m:ℝ))/2
  have hm0 : 0 < m := by omega
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0' : 0 < (m:ℝ) := by positivity
  have ha : 0 ≤ a := by
    dsimp [a]
    have HH := (div_le_iff₀ hm0').2 (show (1:ℝ) ≤ 1*m by nlinarith)
    linarith
  have ha' : a < 1/2 := by dsimp [a]; linarith [one_div_pos.mpr hm0']
  refine ⟨blockSwitch d m a, blockSwitch_finite, blockSwitch_cube ha ha',
    blockSwitch_fatDim hm0 ha ha', ?_⟩
  intro ε he he'
  refine ⟨?_, blockSwitch_open_cover_upper hd hm he he'⟩
  intro k hk
  exact blockSwitch_closed_cover_lower hm he he' hk

/-- The original existential formulation, witnessed by the paper constant. -/
theorem fixed_scale_finite_matching :
    ∃ c : ℝ, 0 < c ∧ ∀ d m : ℕ, 0 < d → 2 ≤ m →
    ∃ V : Set (Fin (d*m) → ℝ), V.Finite ∧ V ⊆ Cube (d*m) ∧ fatDim V 1 = d ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        (∀ k : ℕ, Covers V (1/2+ε) k false → (c * min (m:ℝ) ε⁻¹)^d ≤ (k:ℝ)) ∧
        (∃ k : ℕ, Covers V (1/2+ε) k true ∧ (k:ℝ) ≤ (1+min (m:ℝ) ε⁻¹)^d) := by
  refine ⟨(17*Real.exp (5/2))⁻¹, by positivity, ?_⟩
  simpa [div_eq_mul_inv, mul_comm] using fixed_scale_finite_matching_at_paper_constant

#print axioms fixed_scale_finite_matching_at_paper_constant
#print axioms fixed_scale_finite_matching
end CriticalEntropy
