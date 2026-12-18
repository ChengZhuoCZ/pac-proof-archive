import AbsolutePaper.AbsolutePAC
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace AbsolutePAC.Risk
open MeasureTheory
open scoped BigOperators

variable {T Z : Type*} [Fintype T] [Nonempty T] [MeasurableSpace Z]

/-- A pointwise average of bounded predictors has risk no greater than the average risk. -/
theorem absolute_risk_finite_average (P : Measure Z) (p : T → Z → ℝ) (y : Z → ℝ)
    (hp : ∀ i, Measurable (p i)) (hy : Measurable y)
    (hi : ∀ i, Integrable (fun z => |p i z - y z|) P) :
    (∫ z, |(∑ i, p i z) / Fintype.card T - y z| ∂P) ≤
      (∑ i, ∫ z, |p i z - y z| ∂P)/Fintype.card T := by
  let l (i : T) (z : Z) := |p i z-y z|
  let G (z : Z) := (∑ i, l i z) / Fintype.card T
  let L (z : Z) := |(∑ i,p i z) / Fintype.card T - y z|
  have hL : Measurable L :=
    continuous_abs.measurable.comp (((Finset.measurable_sum _ (fun i _ => hp i)).div_const _).sub hy)
  have hG : Integrable G P :=
    (integrable_finset_sum _ (fun i _ => hi i)).div_const _
  have hle : ∀ z, L z ≤ G z := fun z => average_abs_le (fun i => p i z) (y z)
  have hn : ∀ z, 0 ≤ L z := fun _ => abs_nonneg _
  have hli : Integrable L P :=
    hG.mono hL.aestronglyMeasurable (ae_of_all _ fun z =>
      (by rw [Real.norm_of_nonneg (hn z), Real.norm_of_nonneg ((hn z).trans (hle z))]; exact hle z))
  refine (integral_mono hli hG hle).trans_eq ?_
  change (∫ z, (∑ i,l i z) / _ ∂P) = _
  rw [integral_div,integral_finset_sum _ (fun i _ => hi i)]

theorem exp_finite_average (q : T → ℝ) :
    Real.exp ((∑ i,q i) / Fintype.card T) ≤ (∑ i,Real.exp (q i)) / Fintype.card T := by
  have hc : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  have h := convexOn_exp.map_sum_le
    (t:= (Finset.univ : Finset T)) (w:=fun _ => (Fintype.card T : ℝ)⁻¹) (p:=q)
    (fun _ _ => inv_nonneg.mpr hc.le)
    (by simp [nsmul_eq_mul,hc.ne']) (fun _ _ => Set.mem_univ _)
  simpa only [smul_eq_mul,← Finset.mul_sum,div_eq_inv_mul] using h

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.absolute_risk_finite_average
#print axioms AbsolutePAC.Risk.exp_finite_average
