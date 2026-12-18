import Mathlib.MeasureTheory.Constructions.Pi

namespace AbsolutePAC.Risk
open MeasureTheory

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Each draw from a library of independent variables of the same law has that law. -/
theorem mark_library_eval {V : Type*} [MeasurableSpace V]
    (Q : Measure V) [IsProbabilityMeasure Q] (i : J) :
    MeasurePreserving (fun b : J → V => b i) (Measure.pi fun _ : J => Q) Q := by
  refine ⟨measurable_pi_apply _,?_⟩
  ext S hS
  rw [Measure.map_apply (measurable_pi_apply _) hS]
  let A : J → Set V := Function.update (fun _ => Set.univ) i S
  have he : (fun b : J→V => b i) ⁻¹' S = Set.univ.pi A := by
    ext b
    constructor
    · intro hb j _
      by_cases h : j = i
      · subst j
        simpa [A] using hb
      · simp [A,h]
    · intro hb
      simpa [A] using hb i (Set.mem_univ _)
  rw [he,Measure.pi_pi]
  rw [Finset.prod_eq_single i]
  · simp [A]
  · intro j _ hj
    simp [A,hj]
  · simp

variable {I : Type*} [Fintype I] {V : I → Type*} [∀ t, MeasurableSpace (V t)]

/-- Independent marks in each row are read at any prescribed collection of addresses.
The output has exactly the prescribed product law, so the addresses may be computed
from a separately sampled permutation without changing the seed law. -/
theorem mark_library_select (Q : ∀ t, Measure (V t)) [∀ t, IsProbabilityMeasure (Q t)]
    (slot : I → J) :
    MeasurePreserving (fun b : (∀ t : I, J → V t) => fun t => b t (slot t))
      (Measure.pi fun t : I => Measure.pi fun _ : J => Q t) (Measure.pi Q) :=
  measurePreserving_pi _ _ (fun t => mark_library_eval (Q t) (slot t))

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.mark_library_select
