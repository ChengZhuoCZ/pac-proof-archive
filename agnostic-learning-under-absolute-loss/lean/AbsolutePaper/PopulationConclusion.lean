import AbsolutePaper.RiskRates
import Mathlib.Probability.Moments.Basic

namespace AbsolutePAC.Risk
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
variable {Ω Θ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Nonempty Θ]

/-- Removing the comparator does not require attainment of the infimum. -/
theorem population_mgf_inf (risk : Ω→ℝ) (L : Θ→ℝ) (N b t K : ℝ)
    (hN : 0 < N) (ht : 0 < t)
    (h : ∀ θ, mgf (fun ω => N*(risk ω-L θ)-b) μ t ≤ Real.exp K) :
    mgf (fun ω => N*(risk ω-iInf L)-b) μ t ≤ Real.exp K := by
  let W := mgf (fun ω => N*(risk ω-iInf L)-b) μ t
  change W ≤ _
  by_contra! hb
  have hW : 0 < W := (Real.exp_pos K).trans hb
  have hK : K < Real.log W := by
    rw [← Real.log_exp K]
    exact Real.strictMonoOn_log (Real.exp_pos K) hW hb
  let r := (Real.log W-K)/(2*(t*N))
  have hr : 0 < r := div_pos (sub_pos.mpr hK) (by positivity)
  obtain ⟨θ,hθ⟩ := exists_lt_of_ciInf_lt (f:=L) (show iInf L < iInf L+r by linarith)
  let c := N*(L θ-iInf L)
  have hc : t*c < (Real.log W-K)/2 := by
    have h' : L θ-iInf L < r := by linarith
    have hh := mul_lt_mul_of_pos_left h' (mul_pos ht hN)
    change _ < (t*N)*((Real.log W-K)/(2*(t*N))) at hh
    have he : (t*N)*((Real.log W-K)/(2*(t*N))) = (Real.log W-K)/2 := by
      field_simp <;> ring
    rw [he] at hh
    convert hh using 1 <;> unfold c <;> ring
  have hshift : (fun ω => N*(risk ω-iInf L)-b) =
      fun ω => (N*(risk ω-L θ)-b) + c := by funext ω; unfold c; ring
  have hs : W ≤ Real.exp (K+t*c) := by
    unfold W
    rw [hshift,mgf_add_const,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (h θ) (Real.exp_pos _).le
  exact (not_lt_of_ge hs) (by
    rw [← Real.exp_log hW]
    exact Real.exp_lt_exp.mpr (by linarith))

/-- Exact confidence term obtained from the one-sided exponential estimate in the
manuscript.  Neither minimizer selection nor a degenerate zero-radius exception is needed. -/
theorem population_tail (risk : Ω→ℝ) (L : Θ→ℝ) {N R δ : ℝ} (b : ℝ)
    (hN : 0 < N) (hR : 0 < R) (hδ : 0 < δ) (hδ' : δ < 1)
    (hi : ∀ t > 0, Integrable (fun ω => Real.exp (t*(N*(risk ω-iInf L)-b))) μ)
    (hm : ∀ θ t, 0 < t → mgf (fun ω => N*(risk ω-L θ)-b) μ t ≤
      Real.exp (8*N*R^2*t^2)) :
    μ.real {ω | iInf L+b/N+4*R*Real.sqrt (2*Real.log (1/δ)/N) ≤ risk ω} ≤ δ := by
  let s := 4*R*Real.sqrt (2*Real.log (1/δ)/N)
  have hl : 0 < Real.log (1/δ) := Real.log_pos ((lt_div_iff₀ hδ).mpr (by simpa using hδ'))
  have hs : 0 < s := by unfold s; positivity
  let t := s/(16*R^2)
  have ht : 0 < t := by unfold t; positivity
  have hmg := population_mgf_inf risk L N b t (8*N*R^2*t^2) hN ht (fun θ => hm θ t ht)
  have hmark := measure_ge_le_exp_mul_mgf (N*s) ht.le (hi t ht)
  have hexp : -(t*(N*s))+8*N*R^2*t^2 = -(N*s^2)/(32*R^2) := by
    unfold t
    field_simp
    ring
  have hrad := exponential_tail_radius hδ hδ'.le hR hN
  change Real.exp (-(N*s^2)/(32*R^2)) = δ at hrad
  calc
    μ.real {ω | iInf L+b/N+s ≤ risk ω} ≤ μ.real {ω | N*s ≤ N*(risk ω-iInf L)-b} := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω hw
      change iInf L+b/N+s ≤ risk ω at hw
      have he : b/N * N = b := div_mul_cancel₀ b hN.ne'
      change N*s ≤ N*(risk ω-iInf L)-b
      nlinarith [mul_le_mul_of_nonneg_right hw hN.le]
    _ ≤ Real.exp (-t*(N*s)) * mgf (fun ω => N*(risk ω-iInf L)-b) μ t := hmark
    _ ≤ Real.exp (-t*(N*s)) * Real.exp (8*N*R^2*t^2) :=
      mul_le_mul_of_nonneg_left hmg (Real.exp_pos _).le
    _ = δ := by rw [← Real.exp_add, show -t*(N*s) = -(t*(N*s)) by ring,hexp,hrad]

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.population_mgf_inf
#print axioms AbsolutePAC.Risk.population_tail
