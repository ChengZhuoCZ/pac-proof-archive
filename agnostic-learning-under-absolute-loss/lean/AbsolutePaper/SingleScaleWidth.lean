import AbsolutePaper.Width
import AbsolutePaper.WidthBridge
import AbsolutePaper.WidthTrivial
import AbsolutePaper.PartialLogFree

namespace AbsolutePAC.Threshold
open scoped BigOperators

variable {I X F : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Nonempty F]

theorem rademacher_width_single_scale (f : F → X → ℝ) (x : I → X)
    {R a : ℝ} (ha : 0 < a)
    (hf : ∀ θ i, f θ (x i) ∈ Set.Icc (-R) R) (d : ℕ)
    (hfat : ∀ xs : Fin (d+1) → X, ¬ ListFatShatters f xs a) :
    (∑ σ : I→Bool, AbsolutePAC.support Finset.univ (fun θ i => f θ (x i)) σ) /
      Fintype.card (I→Bool) ≤
      (Fintype.card I : ℝ)*a + max (R-a) 0 *
        (Partial.chainConstant*Real.sqrt ((Fintype.card I : ℝ)*d)) := by
  by_cases h : R ≤ a
  · rw [max_eq_right (sub_nonpos.mpr h),zero_mul,add_zero]
    exact AbsolutePAC.mean_support_top_scale _ h hf
  · have haR := (lt_of_not_ge h).le
    rw [max_eq_left (sub_nonneg.mpr haR)]
    apply single_scale_of_partial_bound _ ha haR hf
    intro t _ g
    let u (σ : I→Bool) (i : I) := cut a (f (g σ) (x i)) t
    have hh := Partial.partial_rademacher_logFree (thresholdClass f x a t) d
      (threshold_cutoff_of_fat f x ha hfat) u (fun σ => ⟨g σ,rfl⟩)
    letI : Nonempty (I→Bool) := ⟨fun _ => false⟩
    have hc : 0 < (Fintype.card (I→Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
    have hscale := (div_le_iff₀ hc).mp hh
    change (∑ σ, ∑ i, partialScore (σ i) (u σ i)) ≤ _
    exact hscale.trans_eq (mul_comm _ _)

end AbsolutePAC.Threshold

#print axioms AbsolutePAC.Threshold.rademacher_width_single_scale
