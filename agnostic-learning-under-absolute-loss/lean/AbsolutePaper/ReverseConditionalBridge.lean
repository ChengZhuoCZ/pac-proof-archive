import AbsolutePaper.FiniteConditional
import AbsolutePaper.ConditionalPullback
import AbsolutePaper.SmallerConditional

namespace AbsolutePAC.Risk
open MeasureTheory
variable {X I J K : Type*} [MeasurableSpace X] [MeasurableSpace I] [MeasurableSpace J]
  [MeasurableSpace K] [Fintype I] [Nonempty I] [Fintype J] [DecidableEq J]
  [MeasurableSingletonClass I] [MeasurableSingletonClass J]

/-- Reverse conditioning in the canonical model: expose arbitrary side data and a finite
observation of the hidden index, but not its independent fresh mark. -/
theorem condExp_reverse_mark (Q : Measure X) (P : Measure K)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (obs : I → J) (D : (X×I)×K → ℝ) (hD : Measurable D) {B : ℝ}
    (hB : ∀ w, ‖D w‖ ≤ B) :
    ((Q.prod (uniformFinite I)).prod P)[D|MeasurableSpace.comap
        (fun w : (X×I)×K => (w.1.1,obs w.1.2)) inferInstance]
      =ᵐ[(Q.prod (uniformFinite I)).prod P]
      fun w => fiberAverage obs (fun i => ∫ u, D ((w.1.1,i),u) ∂P) (obs w.1.2) := by
  let M₀ := Q.prod (uniformFinite I)
  let M := M₀.prod P
  let p (w : (X×I)×K) := w.1
  let o (w : X×I) := (w.1,obs w.2)
  let d (w : X×I) := ∫ u, D (w,u) ∂P
  have ho : Measurable o := measurable_fst.prodMk ((measurable_of_countable obs).comp measurable_snd)
  have hm : (MeasurableSpace.comap o (inferInstance : MeasurableSpace (X×J))) ≤ (inferInstance : MeasurableSpace (X×I)) := ho.comap_le
  have h₂ : (firstInfo (X:=X×I) (Y:=K)) ≤ (inferInstance : MeasurableSpace ((X×I)×K)) := measurable_fst.comap_le
  have h₁₂ : (MeasurableSpace.comap o (inferInstance : MeasurableSpace (X×J))).comap p ≤ (firstInfo (X:=X×I) (Y:=K)) := MeasurableSpace.comap_mono hm
  have hp : MeasurePreserving p M M₀ := ⟨measurable_fst,by simp [M,p]⟩
  have hi : Integrable D M := (integrable_const B).mono hD.aestronglyMeasurable
    (ae_of_all _ fun w => (hB w).trans (le_abs_self B))
  have hd : Measurable d := hD.stronglyMeasurable.integral_prod_right'.measurable
  have hdi : Integrable d M₀ := hi.integral_prod_left
  have hdb (x : X×I) : ‖d x‖ ≤ B := by
    change ‖∫ u, D (x,u) ∂P‖ ≤ B
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      (∫ u, ‖D (x,u)‖ ∂P) ≤ ∫ _u, B ∂P := by
        have hF : Measurable (fun u => D (x,u)) := hD.comp (measurable_const.prodMk measurable_id)
        have hFi : Integrable (fun u => D (x,u)) P :=
          (integrable_const B).mono hF.aestronglyMeasurable (ae_of_all _ fun u =>
            (hB (x,u)).trans (le_abs_self B))
        exact integral_mono hFi.norm (integrable_const B) (fun u => hB (x,u))
      _ = _ := by simp
  change M[D|MeasurableSpace.comap (o ∘ p) inferInstance] =ᵐ[M] _
  rw [← MeasurableSpace.comap_comp]
  have hA := condExp_product_first D hD.stronglyMeasurable hi
  calc
    M[D|(MeasurableSpace.comap o (inferInstance : MeasurableSpace (X×J))).comap p] =ᵐ[M] M[M[D|(firstInfo (X:=X×I) (Y:=K))]|(MeasurableSpace.comap o (inferInstance : MeasurableSpace (X×J))).comap p] :=
      (condExp_condExp_of_le h₁₂ h₂).symm
    _ =ᵐ[M] M[d ∘ p|(MeasurableSpace.comap o (inferInstance : MeasurableSpace (X×J))).comap p] := condExp_congr_ae hA
    _ =ᵐ[M] (M₀[d|(MeasurableSpace.comap o (inferInstance : MeasurableSpace (X×J)))]) ∘ p := condExp_measurePreserving_pullback hp hm hdi
    _ =ᵐ[M] _ := hp.quasiMeasurePreserving.ae_eq_comp
      (condExp_finite_observation Q obs d hd hdb)

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.condExp_reverse_mark
