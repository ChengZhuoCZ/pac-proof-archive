import AbsolutePaper.MarkLibrary

namespace AbsolutePAC.Risk
open MeasureTheory Set
variable {A I J : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype I] [Fintype J] [DecidableEq J] {V : I → Type*} [∀ t, MeasurableSpace (V t)]

/-- Choosing an address from an independent finite source does not introduce
dependence between the source and the selected bank entries. -/
theorem mark_library_independent_selection (K : Measure A) [IsProbabilityMeasure K]
    (Q : ∀ t, Measure (V t)) [∀ t, IsProbabilityMeasure (Q t)] (slot : A → I → J) :
    MeasurePreserving
      (fun w : A×(∀ t : I,J→V t) => (w.1,fun t => w.2 t (slot w.1 t)))
      (K.prod (Measure.pi fun t : I => Measure.pi fun _ : J => Q t))
      (K.prod (Measure.pi Q)) := by
  apply MeasurePreserving.skew_product (f:=id)
    (g:=fun a (b : ∀ t : I,J→V t) t => b t (slot a t))
    (MeasurePreserving.id K)
  · apply measurable_pi_lambda
    intro t s hs
    have he : (fun w : A×(∀ t : I,J→V t) => w.2 t (slot w.1 t)) ⁻¹' s =
        ⋃ a : A, ({a} : Set A) ×ˢ ((fun b : ∀ t : I,J→V t => b t (slot a t)) ⁻¹' s) := by
      ext w
      simp only [mem_preimage,mem_iUnion,mem_prod,mem_singleton_iff]
      exact ⟨fun h => ⟨w.1,rfl,h⟩, fun ⟨a,h,hs'⟩ => h.symm ▸ hs'⟩
    change MeasurableSet ((fun w : A×(∀ t : I,J→V t) => w.2 t (slot w.1 t)) ⁻¹' s)
    rw [he]
    refine MeasurableSet.iUnion fun a => (measurableSet_singleton a).prod ?_
    have hb : Measurable (fun b : (∀ k : I,J→V k) => b t (slot a t)) :=
      (measurable_pi_apply (slot a t)).comp (measurable_pi_apply t)
    exact hb hs
  · exact ae_of_all _ fun a => (mark_library_select Q (slot a)).map_eq

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.mark_library_independent_selection
