import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory
namespace CriticalEntropy

/-- The mean on one positive-mass cell gives a contractive approximation from external centers. -/
theorem mean_cell_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (hμ : 0 < μ.real Set.univ) (g : α → ℝ) (hg : Integrable g μ)
    (hg2 : Integrable (fun x => (g x)^2) μ) (c : ℝ) :
    μ.real Set.univ * (c-(∫ x, g x ∂μ)/μ.real Set.univ)^2 ≤
      ∫ x, (c-g x)^2 ∂μ := by
  let m := μ.real Set.univ
  let u := (∫ x, g x ∂μ)/m
  have hu : m*u = ∫ x, g x ∂μ := by dsimp [u]; field_simp [hμ.ne']
  have expand (z : ℝ) : (∫ x, (z-g x)^2 ∂μ) =
      m*z^2 - 2*z*(∫ x, g x ∂μ) + ∫ x, (g x)^2 ∂μ := by
    have H (x : α) : (z-g x)^2 = z^2 - (2*z)*g x + (g x)^2 := by ring
    simp_rw [H]
    let F : α → ℝ := fun x => z^2-(2*z)*g x
    have hF : Integrable F μ := (integrable_const _).sub (hg.const_mul _)
    have hG : Integrable (fun x => (2*z)*g x) μ := hg.const_mul _
    calc
      _ = (∫ x, F x ∂μ) + ∫ x, (g x)^2 ∂μ := integral_add hF hg2
      _ = _ := by
        change (∫ x, z^2-(2*z)*g x ∂μ) + (∫ x, (g x)^2 ∂μ) = _
        have e : (∫ x : α, z^2-(2*z)*g x ∂μ) =
            (∫ _ : α, z^2 ∂μ) - ∫ x, (2*z)*g x ∂μ :=
          integral_sub (integrable_const (z^2)) hG
        rw [e, integral_const, integral_const_mul, smul_eq_mul]
  have hp : 0 ≤ ∫ x, (u-g x)^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  rw [expand u] at hp
  rw [← hu] at hp
  change m*(c-u)^2 ≤ ∫ x, (c-g x)^2 ∂μ
  rw [expand c, ← hu]
  nlinarith

#print axioms mean_cell_sq_le
end CriticalEntropy
