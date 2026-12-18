import AbsolutePaper.AbsolutePAC
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

namespace AbsolutePAC.Risk

open MeasureTheory
variable {F X : Type*} [Nonempty F] [MeasurableSpace X] {m : ℕ}

noncomputable def empiricalData (f : F → X → ℝ) (z : Fin m → X × ℝ) : ℝ :=
  empirical Finset.univ (fun θ j => f θ (z j).1) (fun j => (z j).2)

def endpointData (R : ℝ) (i : Fin m) (s : Fin m → Bool) (a : ℝ)
    (z : Fin m → X × ℝ) : Fin m → X × ℝ :=
  fun j => ((z j).1, Function.update (filling R (fun k => (z k).2) i s) i a j)

theorem measurable_endpointData (R : ℝ) (i : Fin m) (s : Fin m → Bool) (a : ℝ) :
    Measurable (endpointData (X:=X) R i s a) := by
  apply measurable_pi_lambda
  intro j
  apply Measurable.prodMk
  · exact (measurable_pi_apply j).fst
  · by_cases h : j = i
    · subst j
      simpa [endpointData] using (measurable_const (a:=a) :
        Measurable (fun _ : Fin m → X × ℝ => a))
    · simp only [endpointData,Function.update_of_ne h,filling]
      split
      · exact (measurable_pi_apply j).snd
      · exact measurable_const

theorem measurable_pathPrediction (f : F → X → ℝ) (hm : Measurable (empiricalData (m:=m) f))
    (R : ℝ) (i : Fin m) (s : Fin m → Bool) :
    Measurable (fun z : Fin m → X × ℝ =>
      pathPrediction R (fun θ j => f θ (z j).1) (fun j => (z j).2) i s) := by
  exact ((hm.comp (measurable_endpointData R i s (-R))).sub
    (hm.comp (measurable_endpointData R i s R))).div_const 2

theorem measurable_seededPrediction (f : F → X → ℝ) (hm : Measurable (empiricalData (m:=m) f))
    (R : ℝ) (i : Fin m) (u : Seed m) :
    Measurable (fun z : Fin m → X × ℝ =>
      seededPrediction R (fun θ j => f θ (z j).1) (fun j => (z j).2) i u) := by
  have hperm : Measurable (fun z : Fin m → X × ℝ => fun j => z (u.1 j)) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply (u.1 j))
  exact (measurable_pathPrediction f hm R (u.1.symm i) u.2).comp hperm

theorem measurable_averagedPrediction (f : F → X → ℝ) (hm : Measurable (empiricalData (m:=m) f))
    (R : ℝ) (i : Fin m) :
    Measurable (fun z : Fin m → X × ℝ =>
      averagedPrediction R (fun θ j => f θ (z j).1) (fun j => (z j).2) i) := by
  apply Measurable.div_const
  exact Finset.measurable_sum _ fun u _ => measurable_seededPrediction f hm R i u

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.measurable_seededPrediction
#print axioms AbsolutePAC.Risk.measurable_averagedPrediction
