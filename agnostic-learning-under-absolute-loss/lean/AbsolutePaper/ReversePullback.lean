import AbsolutePaper.ReverseConditionalBridge

namespace AbsolutePAC.Risk
open MeasureTheory

variable {Ω X I J K : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace K]
  [Fintype I] [Nonempty I] [Fintype J] [DecidableEq J]
  [MeasurableSingletonClass I] [MeasurableSingletonClass J]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem condExp_reverse_pullback_upper (Q : Measure X) (P : Measure K)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (e : Ω→(X×I)×K) (he : MeasurePreserving e μ ((Q.prod (uniformFinite I)).prod P))
    (obs : I→J) (D : (X×I)×K→ℝ) (hD : Measurable D) {B b : ℝ}
    (hB : ∀ w, ‖D w‖ ≤ B) {m : MeasurableSpace Ω}
    (hm : m ≤ MeasurableSpace.comap (fun ω => ((e ω).1.1,obs (e ω).1.2)) inferInstance)
    (hmean : ∀ ω, fiberAverage obs (fun i => ∫ u, D (((e ω).1.1,i),u) ∂P)
        (obs (e ω).1.2) ≤ b) :
    ∀ᵐ ω ∂μ, μ[D ∘ e|m] ω ≤ b := by
  letI : MeasurableSpace Ω := mΩ
  let M := (Q.prod (uniformFinite I)).prod P
  let o (w : (X×I)×K) := (w.1.1,obs w.1.2)
  have ho : Measurable o :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_of_countable obs).comp (measurable_snd.comp measurable_fst))
  have hi : Integrable D M := (integrable_const B).mono hD.aestronglyMeasurable
    (ae_of_all _ fun w => (hB w).trans (le_abs_self B))
  have h := (condExp_measurePreserving_pullback he ho.comap_le hi).trans
    (he.quasiMeasurePreserving.ae_eq_comp (condExp_reverse_mark Q P obs D hD hB))
  rw [MeasurableSpace.comap_comp] at h
  exact condExp_tower_upper hm (ho.comp he.measurable).comap_le (h.mono fun ω hω => by
    change μ[D ∘ e|MeasurableSpace.comap (o ∘ e) inferInstance] ω ≤ b
    rw [hω]
    exact hmean ω)

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.condExp_reverse_pullback_upper
