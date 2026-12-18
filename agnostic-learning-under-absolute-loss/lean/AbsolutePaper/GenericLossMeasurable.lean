import AbsolutePaper.FiniteSideMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

namespace AbsolutePAC.Risk
open MeasureTheory

variable {A T X Y : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace T] [MeasurableSpace X] [MeasurableSpace Y]

theorem measurable_curried_finite (p : A → T×X→Y)
    (hp : ∀ a, Measurable (p a)) :
    Measurable (fun w : (A×T)×X => p w.1.1 (w.1.2,w.2)) := by
  have h : Measurable (fun w : A×(T×X) => p w.1 w.2) :=
    measurable_finite_side (fun w => p w.1 w.2) hp
  exact h.comp MeasurableEquiv.prodAssoc.measurable

theorem measurable_finite_loss_difference (p : A → T×X→ℝ)
    (hp : ∀ a, Measurable (p a)) (g : X→ℝ) (hg : Measurable g) :
    Measurable (fun z : (A×T)×(X×ℝ) =>
      |p z.1.1 (z.1.2,z.2.1)-z.2.2|-|g z.2.1-z.2.2|) := by
  have h : Measurable (fun w : (A×T)×X => p w.1.1 (w.1.2,w.2)) :=
    measurable_curried_finite p hp
  have j : Measurable (fun z : (A×T)×(X×ℝ) => p z.1.1 (z.1.2,z.2.1)) :=
    h.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact (continuous_abs.measurable.comp
    (j.sub (measurable_snd.comp measurable_snd))).sub
      (continuous_abs.measurable.comp ((hg.comp (measurable_fst.comp measurable_snd)).sub
        (measurable_snd.comp measurable_snd)))

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.measurable_curried_finite
#print axioms AbsolutePAC.Risk.measurable_finite_loss_difference
