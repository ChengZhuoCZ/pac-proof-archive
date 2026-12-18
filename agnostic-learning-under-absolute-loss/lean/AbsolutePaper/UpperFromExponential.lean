import AbsolutePaper.PopulationRates
import AbsolutePaper.BoundedRisk

namespace AbsolutePAC.Risk
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

section Common
variable {Ω F : Type*} [MeasurableSpace Ω] [Nonempty F]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem upper_from_exponential {N : ℕ} (hN : 0 < N) {R a C : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (risk : Ω→ℝ) (L : F→ℝ) (hr : Measurable risk)
    (hbounded : ∀ ω, risk ω ∈ Set.Icc 0 (2*R))
    (hm : ∀ (g : F) u, 0 < u →
      mgf (fun ω => (N:ℝ)*(risk ω-L g)-
        ∑ k ∈ Finset.range N,localRiskBudget a R C d k) μ u ≤ Real.exp (8*(N:ℝ)*R^2*u^2)) :
    μ.real {ω | iInf L+a+2*C*max (R-a) 0*Real.sqrt ((d:ℝ)/(N:ℝ))+
      4*R*Real.sqrt (2*Real.log (1/δ)/(N:ℝ)) < risk ω} ≤ δ := by
  let b := ∑ k ∈ Finset.range N,localRiskBudget a R C d k
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hi (u : ℝ) (_hu : 0 < u) :
      Integrable (fun ω => Real.exp (u*((N:ℝ)*(risk ω-iInf L)-b))) μ := by
    have hmeas := ((hr.sub_const (iInf L)).const_mul (N:ℝ)).sub_const b
    refine exp_mul_integrable_of_abs_bound hmeas.aemeasurable
      (B:=(N:ℝ)*(2*R+|iInf L|)+|b|) ?_ u
    apply ae_of_all
    intro ω
    have ht : |risk ω-iInf L| ≤ risk ω+|iInf L| := by
      simpa only [sub_eq_add_neg,abs_neg,abs_of_nonneg (hbounded ω).1] using
        abs_add_le (risk ω) (-iInf L)
    calc
      _ ≤ |(N:ℝ)*(risk ω-iInf L)|+|b| := by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le ((N:ℝ)*(risk ω-iInf L)) (-b)
      _ ≤ _ := by
        rw [abs_mul,abs_of_nonneg hN'.le]
        gcongr
        exact ht.trans (add_le_add_right (hbounded ω).2 _)
  have ht := population_tail risk L b hN' hR hδ hδ' hi hm
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ht
  intro ω hw
  have hb : b/(N:ℝ) ≤ a+2*C*max (R-a) 0*Real.sqrt ((d:ℝ)/(N:ℝ)) :=
    localRiskBudget_average hN hC
  change iInf L+b/N+4*R*Real.sqrt (2*Real.log (1/δ)/(N:ℝ)) ≤ risk ω
  change iInf L+a+2*C*max (R-a) 0*Real.sqrt ((d:ℝ)/(N:ℝ))+
      4*R*Real.sqrt (2*Real.log (1/δ)/(N:ℝ)) < risk ω at hw
  linarith
end Common

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.upper_from_exponential
