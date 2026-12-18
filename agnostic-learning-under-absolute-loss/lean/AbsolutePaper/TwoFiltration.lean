import AbsolutePaper.BoundedExposure
import AbsolutePaper.RiskSubGaussian
import Mathlib.Algebra.BigOperators.Intervals

namespace AbsolutePAC.Risk
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The reusable two-exposure estimate, at the original constant.  Forward is revealed
as the negative loss difference, and reverse as the positive difference in reverse order. -/
theorem two_filtration_mgf (N : ℕ) (R : ℝ≥0) (hR : 0 < R)
    (U V : ℕ → Ω → ℝ) (A G : ℕ → MeasurableSpace Ω)
    (hA : ∀ k, A k ≤ mΩ) (hG : ∀ k, G k ≤ mΩ)
    (hAm : Monotone A) (hGm : Monotone G)
    (hUa : ∀ k, Measurable[A (k+1)] (U k))
    (hVa : ∀ k, Measurable[G (k+1)] (V k))
    (hUi : ∀ k, Integrable (U k) μ) (hVi : ∀ k, Integrable (V k) μ)
    (hUb : ∀ k, ∀ᵐ ω ∂μ, -(2*(R:ℝ)) ≤ U k ω ∧ U k ω ≤ 2*(R:ℝ))
    (hVb : ∀ k, ∀ᵐ ω ∂μ, -(2*(R:ℝ)) ≤ V k ω ∧ V k ω ≤ 2*(R:ℝ))
    (Fwd Rev : ℕ → Ω → ℝ)
    (hFwd : ∀ k, μ[U k|A k] =ᵐ[μ] -(Fwd k))
    (hRev : ∀ k, ∀ᵐ ω ∂μ, (μ[V k|G k]) ω ≤ Rev (N-1-k) ω)
    (hOpp : ∀ k < N, ∀ ω, V k ω = -U (N-1-k) ω)
    (E : Ω → ℝ) (hE : ∀ t, Integrable (fun ω => Real.exp (t*E ω)) μ)
    (hcomp : ∀ᵐ ω ∂μ, E ω ≤ ∑ k ∈ Finset.range N,(Fwd k ω - Rev k ω))
    {t : ℝ} (ht : 0 ≤ t) :
    mgf E μ t ≤ Real.exp (8*(N:ℝ)*(R:ℝ)^2*t^2) := by
  let F (ω : Ω) := ∑ k ∈ Finset.range N, (U k ω - (μ[U k|A k]) ω)
  let B (ω : Ω) := ∑ k ∈ Finset.range N, (V k ω - (μ[V k|G k]) ω)
  have hB : 0 < 2*R := by positivity
  have hFsg : HasSubgaussianMGF F ((N:ℝ≥0)*(2*R)^2) μ :=
    bounded_centered_exposure U A hA hAm hUa hUi (2*R) hB (by simpa using hUb) N
  have hBsg : HasSubgaussianMGF B ((N:ℝ≥0)*(2*R)^2) μ :=
    bounded_centered_exposure V G hG hGm hVa hVi (2*R) hB (by simpa using hVb) N
  have hsum := subgaussian_dependent_add_same hFsg hBsg
  have hdom : ∀ᵐ ω ∂μ, E ω ≤ F ω + B ω := by
    filter_upwards [hcomp,ae_all_iff.mpr hFwd,ae_all_iff.mpr hRev] with ω hω hf hr
    have eF : F ω = ∑ k ∈ Finset.range N, (U k ω+Fwd k ω) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hf k]
      simp
    have hB' : ∑ k ∈ Finset.range N, (-U k ω-Rev k ω) ≤ B ω := by
      unfold B
      rw [← Finset.sum_range_reflect (fun k => -U k ω-Rev k ω) N]
      apply Finset.sum_le_sum
      intro k hk
      rw [hOpp k (Finset.mem_range.mp hk)]
      exact sub_le_sub_left (hr k) _
    have e : ∑ k ∈ Finset.range N,(Fwd k ω - Rev k ω) =
        F ω + ∑ k ∈ Finset.range N, (-U k ω-Rev k ω) := by
      rw [eF,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    exact (hω.trans_eq e).trans (add_le_add_left hB' _)
  refine (integral_mono_ae (hE t) (hsum.integrable_exp_mul t) ?_).trans ?_
  · exact hdom.mono fun ω h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)
  · convert hsum.mgf_le t using 1
    congr 1
    push_cast
    ring

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.two_filtration_mgf
