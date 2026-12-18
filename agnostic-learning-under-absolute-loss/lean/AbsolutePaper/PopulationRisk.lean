import AbsolutePaper.RiskBounds
import AbsolutePaper.RiskJensen

namespace AbsolutePAC.Risk
open MeasureTheory
open scoped BigOperators
variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]

noncomputable def populationRisk (P : Measure (X×ℝ)) (h : X→ℝ) : ℝ :=
  ∫ z, |h z.1-z.2| ∂P

theorem absolute_integrable_of_range (P : Measure (X×ℝ)) [IsProbabilityMeasure P]
    {R : ℝ} {h : X→ℝ} (hh : Measurable h) (hb : ∀ x, h x ∈ Set.Icc (-R) R)
    (hY : ∀ᵐ z ∂P, z.2 ∈ Set.Icc (-R) R) :
    Integrable (fun z : X×ℝ => |h z.1-z.2|) P := by
  have hm := continuous_abs.measurable.comp ((hh.comp measurable_fst).sub measurable_snd)
  refine (integrable_const (2*R)).mono hm.aestronglyMeasurable ?_
  filter_upwards [hY] with z hz
  have ha : |h z.1-z.2| ≤ 2*R := abs_le.mpr ⟨by linarith [(hb z.1).1,hz.2],
    by linarith [(hb z.1).2,hz.1]⟩
  simpa only [Real.norm_eq_abs,abs_abs] using ha.trans (le_abs_self (2*R))

theorem populationRisk_range (P : Measure (X×ℝ)) [IsProbabilityMeasure P]
    {R : ℝ} {h : X→ℝ} (hh : Measurable h) (hb : ∀ x, h x ∈ Set.Icc (-R) R)
    (hY : ∀ᵐ z ∂P, z.2 ∈ Set.Icc (-R) R) :
    populationRisk P h ∈ Set.Icc 0 (2*R) := by
  constructor
  · exact integral_nonneg (fun z => abs_nonneg _)
  · let L (z : X×ℝ) := |h z.1-z.2|
    have hL : Integrable L P := absolute_integrable_of_range P hh hb hY
    have ha : ∀ᵐ z ∂P, L z ≤ 2*R := by
      filter_upwards [hY] with z hz
      exact abs_le.mpr ⟨by linarith [(hb z.1).1,hz.2],by linarith [(hb z.1).2,hz.1]⟩
    exact (integral_mono_ae hL (integrable_const (2*R)) ha).trans_eq (by simp)

theorem measurable_populationRisk (P : Measure (X×ℝ)) [IsProbabilityMeasure P] (h : A×X→ℝ)
    (hh : Measurable h) : Measurable (fun a => populationRisk P (fun x => h (a,x))) := by
  let D (w : A×(X×ℝ)) := |h (w.1,w.2.1)-w.2.2|
  have hm : Measurable D :=
    continuous_abs.measurable.comp ((hh.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
      (measurable_snd.comp measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem populationRisk_difference (P : Measure (X×ℝ)) [IsProbabilityMeasure P]
    {R : ℝ} {f g : X→ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfB : ∀ x, f x ∈ Set.Icc (-R) R) (hgB : ∀ x, g x ∈ Set.Icc (-R) R)
    (hY : ∀ᵐ z ∂P, z.2 ∈ Set.Icc (-R) R) :
    (∫ z, |f z.1-z.2|-|g z.1-z.2| ∂P) = populationRisk P f-populationRisk P g :=
  integral_sub (absolute_integrable_of_range P hf hfB hY)
    (absolute_integrable_of_range P hg hgB hY)

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.populationRisk_range
#print axioms AbsolutePAC.Risk.measurable_populationRisk
#print axioms AbsolutePAC.Risk.populationRisk_difference
