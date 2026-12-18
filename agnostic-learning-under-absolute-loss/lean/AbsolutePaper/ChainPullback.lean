import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Archimedean

namespace AbsolutePAC.Partial
open scoped BigOperators

variable {Ω U : Type*} [DecidableEq U]

def pullCell (A : Finset Ω) (g : Ω → U) (B : Finset U) : Finset Ω :=
  A.filter fun x => g x ∈ B

def pushWeight (p : Ω → ℝ) (A : Finset Ω) (g : Ω → U) (u : U) : ℝ :=
  ∑ x ∈ A.filter (fun x => g x = u), p x

theorem pullCell_weight (p : Ω → ℝ) (A : Finset Ω) (g : Ω → U) (B : Finset U) :
    (∑ u ∈ B, pushWeight p A g u) = ∑ x ∈ pullCell A g B, p x := by
  exact Finset.sum_fiberwise_eq_sum_filter A B g p

theorem pushWeight_pos (p : Ω → ℝ) (A : Finset Ω) (g : Ω → U)
    (hp : ∀ x ∈ A, 0 < p x) (u : U) (hu : u ∈ A.image g) :
    0 < pushWeight p A g u := by
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hu
  exact Finset.sum_pos (fun x hx => hp x (Finset.mem_filter.mp hx).1)
    ⟨x,Finset.mem_filter.mpr ⟨hx,he⟩⟩

theorem pullCells_cover (A : Finset Ω) (g : Ω → U) (cells : List (Finset U))
    (hc : ∀ u, u ∈ A.image g ↔ ∃ B ∈ cells, u ∈ B) (x : Ω) :
    x ∈ A ↔ ∃ C ∈ cells.map (pullCell A g), x ∈ C := by
  constructor
  · intro hx
    obtain ⟨B,hB,huB⟩ := (hc (g x)).mp (Finset.mem_image_of_mem g hx)
    exact ⟨pullCell A g B,List.mem_map.mpr ⟨B,hB,rfl⟩,Finset.mem_filter.mpr ⟨hx,huB⟩⟩
  · rintro ⟨C,hC,hx⟩
    obtain ⟨B,_,rfl⟩ := List.mem_map.mp hC
    exact (Finset.mem_filter.mp hx).1

theorem pullCell_disjoint (A : Finset Ω) (g : Ω → U) {B C : Finset U}
    (h : Disjoint B C) : Disjoint (pullCell A g B) (pullCell A g C) := by
  rw [Finset.disjoint_left] at h ⊢
  intro x hx hx'
  exact h (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2

theorem pullCell_event (A : Finset Ω) (g : Ω → U) (B : Finset U) (E : U → Prop)
    [DecidablePred E] :
    (pullCell A g B).filter (fun x => E (g x)) = pullCell A g (B.filter E) := by
  ext x
  simp [pullCell, and_assoc]

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.pullCell_weight
#print axioms AbsolutePAC.Partial.pullCells_cover
