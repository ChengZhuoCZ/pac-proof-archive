import AbsolutePaper.FiniteFiberAverage
import AbsolutePaper.UniformFinite

namespace AbsolutePAC.Risk
open MeasureTheory Set
open scoped BigOperators ENNReal

variable {I J X : Type*} [Fintype I] [Nonempty I] [Fintype J] [DecidableEq J]
  [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableSpace X]

set_option maxHeartbeats 1000000 in
theorem condExp_finite_observation (Q : Measure X) [IsProbabilityMeasure Q]
    (obs : I → J) (d : X×I → ℝ) (hd : Measurable d) {B : ℝ}
    (hB : ∀ p, ‖d p‖ ≤ B) :
    (Q.prod (uniformFinite I))[d|MeasurableSpace.comap (fun p : X×I => (p.1,obs p.2))
        inferInstance] =ᵐ[Q.prod (uniformFinite I)]
      (fun p => fiberAverage obs (fun i => d (p.1,i)) (obs p.2)) := by
  classical
  let M := Q.prod (uniformFinite I)
  let e (p : X×I) := (p.1,obs p.2)
  let g (p : X×J) := fiberAverage obs (fun i => d (p.1,i)) p.2
  have he : Measurable e := measurable_fst.prodMk ((measurable_of_countable obs).comp measurable_snd)
  have hm : MeasurableSpace.comap e (inferInstance : MeasurableSpace (X×J)) ≤
      (inferInstance : MeasurableSpace (X×I)) := he.comap_le
  have hg : Measurable g := by
    have hrow (j : J) : Measurable (fun x : X => g (x,j)) := by
      change Measurable (fun x : X => (∑ i ∈ observationFiber obs j, d (x,i)) /
        ((observationFiber obs j).card : ℝ))
      apply Measurable.div_const
      apply Finset.measurable_sum
      intro i _
      exact hd.comp (measurable_id.prodMk measurable_const)
    intro s hs
    have hx : g ⁻¹' s = ⋃ j : J, ((fun x => g (x,j)) ⁻¹' s) ×ˢ ({j} : Set J) := by
      ext p
      simp only [mem_preimage,mem_iUnion,mem_prod,mem_singleton_iff]
      refine ⟨fun h => ⟨p.2,h,rfl⟩,?_⟩
      rintro ⟨j,h,hj⟩
      change g (p.1,p.2) ∈ s
      rw [hj]
      exact h
    rw [hx]
    exact MeasurableSet.iUnion fun j => (hrow j hs).prod (measurableSet_singleton j)
  have hgB : ∀ p, ‖g p‖ ≤ B := by
    intro p
    have h0 : 0 ≤ B := (norm_nonneg _).trans (hB (p.1,Classical.choice inferInstance))
    by_cases hp : (observationFiber obs p.2).Nonempty
    · have hc : 0 < ((observationFiber obs p.2).card : ℝ) := by exact_mod_cast hp.card_pos
      change ‖(∑ i ∈ observationFiber obs p.2, d (p.1,i)) /
        ((observationFiber obs p.2).card : ℝ)‖ ≤ B
      rw [norm_div, Real.norm_of_nonneg hc.le, div_le_iff₀ hc]
      refine (norm_sum_le _ _).trans ?_
      simpa [mul_comm,nsmul_eq_mul] using
        Finset.sum_le_sum (s:=observationFiber obs p.2) (fun i _ => hB (p.1,i))
    · have hz := Finset.not_nonempty_iff_eq_empty.mp hp
      simpa [g,fiberAverage,hz] using h0
  have hi : Integrable d M :=
    (integrable_const B).mono hd.aestronglyMeasurable (ae_of_all _ fun p =>
      (hB p).trans (le_abs_self B))
  have hgi : Integrable (g ∘ e) M :=
    (integrable_const B).mono (hg.comp he).aestronglyMeasurable
      (ae_of_all _ fun p => (hgB (e p)).trans (le_abs_self B))
  change M[d|MeasurableSpace.comap e inferInstance] =ᵐ[M] g ∘ e
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hm hi (fun _ _ _ => hgi.integrableOn)
  · intro S hS _
    obtain ⟨T,hT,rfl⟩ := hS
    have hU := he hT
    rw [← integral_indicator hU, ← integral_indicator hU]
    rw [integral_prod _ (hgi.indicator hU), integral_prod _ (hi.indicator hU)]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    simp only [integral_uniformFinite]
    congr 1
    let w : J → ℝ := fun j => if (x,j) ∈ T then 1 else 0
    have test := fiberAverage_test obs (fun i => d (x,i)) w
    apply Eq.trans _ (Eq.trans test _)
    · apply Finset.sum_congr rfl
      intro i _
      by_cases hh : (x,obs i) ∈ T <;> simp [Set.indicator,e,g,w,hh]
    · apply Finset.sum_congr rfl
      intro i _
      by_cases hh : (x,obs i) ∈ T <;> simp [Set.indicator,e,w,hh]
  · exact (hg.comp (comap_measurable e)).stronglyMeasurable.aestronglyMeasurable

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.condExp_finite_observation
