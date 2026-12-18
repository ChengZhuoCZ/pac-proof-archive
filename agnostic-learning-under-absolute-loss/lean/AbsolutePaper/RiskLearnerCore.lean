import AbsolutePaper.RiskMeasurable
import Mathlib.MeasureTheory.Integral.Prod

namespace AbsolutePAC.Risk
open MeasureTheory
open scoped BigOperators

variable {F X : Type*} [Nonempty F] [MeasurableSpace X]

def appendQuery {n : ℕ} (z : Fin n → X × ℝ) (x : X) : Fin (n+1) → X × ℝ :=
  Fin.snoc z (x,0)

theorem measurable_appendQuery {n : ℕ} :
    Measurable (fun w : (Fin n → X×ℝ) × X => appendQuery w.1 w.2) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [appendQuery] using (measurable_snd.prodMk measurable_const :
      Measurable (fun w : (Fin n → X×ℝ) × X => (w.2,(0:ℝ))))
  · simpa [appendQuery] using (measurable_pi_apply j).comp measurable_fst

noncomputable def prefixSeedPrediction {n : ℕ} (f : F → X → ℝ) (R : ℝ)
    (u : Seed (n+1)) (z : Fin n → X×ℝ) (x : X) : ℝ :=
  let w := appendQuery z x
  seededPrediction R (fun θ i => f θ (w i).1) (fun i => (w i).2) (Fin.last n) u

noncomputable def prefixMeanPrediction {n : ℕ} (f : F → X → ℝ) (R : ℝ)
    (z : Fin n → X×ℝ) (x : X) : ℝ :=
  let w := appendQuery z x
  averagedPrediction R (fun θ i => f θ (w i).1) (fun i => (w i).2) (Fin.last n)

theorem measurable_prefixSeedPrediction {n : ℕ} (f : F → X → ℝ)
    (hm : Measurable (empiricalData (m:=n+1) f)) (R : ℝ) (u : Seed (n+1)) :
    Measurable (fun w : (Fin n→X×ℝ) × X => prefixSeedPrediction f R u w.1 w.2) :=
  (measurable_seededPrediction f hm R (Fin.last n) u).comp measurable_appendQuery

theorem measurable_prefixMeanPrediction {n : ℕ} (f : F → X → ℝ)
    (hm : Measurable (empiricalData (m:=n+1) f)) (R : ℝ) :
    Measurable (fun w : (Fin n→X×ℝ) × X => prefixMeanPrediction f R w.1 w.2) :=
  (measurable_averagedPrediction f hm R (Fin.last n)).comp measurable_appendQuery

abbrev PrefixSeeds (n : ℕ) := (t : Fin (n+1)) → Seed (t.val+1)

def takePrefix {n : ℕ} (z : Fin n → X×ℝ) (i : Fin (n+1)) : Fin i.val → X×ℝ :=
  fun j => z (Fin.castLE (Nat.lt_succ_iff.mp i.isLt) j)

noncomputable def randomizedLearner {n : ℕ} (f : F → X → ℝ) (R : ℝ)
    (u : PrefixSeeds n) (z : Fin n → X×ℝ) (x : X) : ℝ :=
  (∑ j : Fin (n+1), prefixSeedPrediction f R (u j) (takePrefix z j) x)/(n+1)

noncomputable def deterministicLearner {n : ℕ} (f : F → X → ℝ) (R : ℝ)
    (z : Fin n → X×ℝ) (x : X) : ℝ :=
  (∑ j : Fin (n+1), prefixMeanPrediction f R (takePrefix z j) x)/(n+1)

theorem measurable_takePrefix {n : ℕ} (j : Fin (n+1)) :
    Measurable (fun z : Fin n→X×ℝ => takePrefix z j) := by
  apply measurable_pi_lambda
  intro i
  exact measurable_pi_apply _

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.measurable_prefixSeedPrediction
#print axioms AbsolutePAC.Risk.measurable_prefixMeanPrediction
#print axioms AbsolutePAC.Risk.measurable_takePrefix
