import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Moments.SubGaussian

namespace AbsolutePAC.Risk
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem predictable_mul_expect_le {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {f g : Ω → ℝ} {B : ℝ}
    (hf_m : StronglyMeasurable[m] f) (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (f*g) μ) (hf0 : ∀ ω, 0 ≤ f ω)
    (hB : ∀ᵐ ω ∂μ, (μ[g|m]) ω ≤ B) :
    (∫ ω, f ω*g ω ∂μ) ≤ B * ∫ ω, f ω ∂μ := by
  have he := condExp_mul_of_stronglyMeasurable_left hf_m hfg hg
  have hi : Integrable (f*μ[g|m]) μ := integrable_condExp.congr he
  calc
    _ = ∫ ω, (μ[f*g|m]) ω ∂μ := (integral_condExp hm).symm
    _ = ∫ ω, f ω*(μ[g|m]) ω ∂μ := integral_congr_ae he
    _ ≤ ∫ ω, B*f ω ∂μ := by
      apply integral_mono_ae hi (hf.const_mul B)
      filter_upwards [hB] with ω hω
      simpa only [Pi.mul_apply,mul_comm B] using mul_le_mul_of_nonneg_left hω (hf0 ω)
    _ = _ := integral_const_mul _ _

theorem exp_prefix_conditional_product
    (Y : ℕ → Ω → ℝ) (m : ℕ → MeasurableSpace Ω) (hm : ∀ j, m j ≤ mΩ)
    (t : ℝ) (b : ℕ → ℝ)
    (hmeas : ∀ j, StronglyMeasurable[m j] (fun ω => Real.exp (t*∑ i ∈ Finset.range j, Y i ω)))
    (hpart : ∀ j, Integrable (fun ω => Real.exp (t*∑ i ∈ Finset.range j, Y i ω)) μ)
    (hsingle : ∀ j, Integrable (fun ω => Real.exp (t*Y j ω)) μ)
    (hcond : ∀ j, ∀ᵐ ω ∂μ, (μ[(fun z => Real.exp (t*Y j z))|m j]) ω ≤ Real.exp (b j)) :
    ∀ n, (∫ ω, Real.exp (t*∑ i ∈ Finset.range n, Y i ω) ∂μ) ≤
      Real.exp (∑ i ∈ Finset.range n, b i) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    let f := fun ω => Real.exp (t*∑ i ∈ Finset.range n, Y i ω)
    let g := fun ω => Real.exp (t*Y n ω)
    have he (ω : Ω) : Real.exp (t*∑ i ∈ Finset.range (n+1), Y i ω) = f ω*g ω := by
      simp only [f,g,Finset.sum_range_succ,mul_add,Real.exp_add]
    have hfg : Integrable (f*g) μ := (hpart (n+1)).congr (ae_of_all _ he)
    calc
      _ = ∫ ω,f ω*g ω ∂μ := integral_congr_ae (ae_of_all _ he)
      _ ≤ Real.exp (b n) * ∫ ω,f ω ∂μ :=
        predictable_mul_expect_le (hm n) (hmeas n) (hpart n) (hsingle n) hfg
          (fun ω => (Real.exp_pos _).le) (hcond n)
      _ ≤ Real.exp (b n)*Real.exp (∑ i ∈ Finset.range n,b i) :=
        mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add,Finset.sum_range_succ,add_comm]

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.exp_prefix_conditional_product
