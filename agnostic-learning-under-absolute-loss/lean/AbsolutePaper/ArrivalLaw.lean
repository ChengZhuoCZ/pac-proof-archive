import AbsolutePaper.IIDExposure
import AbsolutePaper.MarkLibraryCoupling
import AbsolutePaper.FiniteUniformMap

namespace AbsolutePAC.Risk
open MeasureTheory Set

variable {I J Z : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [MeasurableSpace Z] [MeasurableSpace (Equiv.Perm I)] [MeasurableSingletonClass (Equiv.Perm I)]
  {U : I → Type*} [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)]
  [∀ i, MeasurableSpace (U i)] [∀ i, MeasurableSingletonClass (U i)]

/-- Reindexing each independent uniform prefix seed by any permutation-dependent
bijection preserves the conditional product law. -/
theorem uniform_seeds_reindex (K : Measure (Equiv.Perm I)) [IsProbabilityMeasure K]
    (e : ∀ π : Equiv.Perm I, ∀ i, U i ≃ U i) :
    MeasurePreserving
      (fun w : (Equiv.Perm I)×(∀ i,U i) => (w.1,fun t => e w.1 t (w.2 t)))
      (K.prod (Measure.pi fun t : I => uniformFinite (U t)))
      (K.prod (Measure.pi fun t : I => uniformFinite (U t))) := by
  apply MeasurePreserving.skew_product (f:=id)
    (g:=fun π (v : ∀ t : I,U t) t => e π t (v t)) (MeasurePreserving.id K)
  · exact measurable_of_countable _
  · exact ae_of_all _ fun π =>
      (measurePreserving_pi _ _ (fun t => uniformFinite_congr (e π t))).map_eq

/-- Changing the names of the sampled points and choosing/reindexing latent seed
bank slots exactly reproduces the joint law used by the actual prefix learner. -/
theorem mark_bank_arrival_law (P : Measure Z) [IsProbabilityMeasure P]
    (K : Measure (Equiv.Perm I)) [IsProbabilityMeasure K]
    (slot : Equiv.Perm I → I → J)
    (e : ∀ π : Equiv.Perm I, ∀ i, U i ≃ U i) :
    MeasurePreserving
      (fun w : ((Equiv.Perm I)×(∀ i,J→U i))×(I→Z) =>
        ((w.1.1, fun t => e w.1.1 t (w.1.2 t (slot w.1.1 t))), w.2 ∘ w.1.1))
      ((K.prod (Measure.pi fun t : I => Measure.pi fun _ : J => uniformFinite (U t))).prod
        (Measure.pi fun _ : I => P))
      ((K.prod (Measure.pi fun t : I => uniformFinite (U t))).prod
        (Measure.pi fun _ : I => P)) := by
  let Q : Measure ((Equiv.Perm I)×(∀ i,U i)) :=
    K.prod (Measure.pi fun t : I => uniformFinite (U t))
  have hdata : MeasurePreserving (fun w : ((Equiv.Perm I)×(∀ i,U i))×(I→Z) =>
      (w.1,w.2 ∘ w.1.1)) (Q.prod (Measure.pi fun _ : I => P)) (Q.prod (Measure.pi fun _ : I => P)) := by
    apply MeasurePreserving.skew_product (f:=id) (g:=fun w z => z ∘ w.1) (MeasurePreserving.id Q)
    · have h := (iid_random_permutation P K).measurable
      exact measurable_snd.comp (h.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    · exact ae_of_all _ fun w => (iid_coordinate_permutation P w.1).map_eq
  have hmark := (uniform_seeds_reindex K e).comp (mark_library_independent_selection K
    (fun t : I => uniformFinite (U t)) slot)
  exact hdata.comp (hmark.prod (MeasurePreserving.id _))

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.mark_bank_arrival_law
