import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Archimedean

namespace AbsolutePAC.Partial

open scoped BigOperators

variable {Ω : Type*} [DecidableEq Ω]

def unionCells : List (Finset Ω) → Finset Ω
  | [] => ∅
  | A::As => A ∪ unionCells As

theorem mem_unionCells (cells : List (Finset Ω)) (x : Ω) :
    x ∈ unionCells cells ↔ ∃ A ∈ cells, x ∈ A := by
  induction cells with
  | nil => simp [unionCells]
  | cons a l ih => simp [unionCells, ih, or_and_right]; aesop

theorem disjoint_unionCells (A : Finset Ω) (cells : List (Finset Ω))
    (h : ∀ B ∈ cells, Disjoint A B) : Disjoint A (unionCells cells) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨B,hB,hxB⟩ := (mem_unionCells cells x).mp hx'
  exact Finset.disjoint_left.mp (h B hB) hx hxB

theorem sum_cells_mass (p : Ω → ℝ) (cells : List (Finset Ω)) (hdis : cells.Pairwise Disjoint) :
    (cells.map (fun A => ∑ x ∈ A, p x)).sum = ∑ x ∈ unionCells cells, p x := by
  induction cells with
  | nil => simp [unionCells]
  | cons A l ih =>
    have hh := List.pairwise_cons.mp hdis
    simp only [List.map_cons,List.sum_cons,unionCells, ih hh.2]
    rw [Finset.sum_union (disjoint_unionCells A l hh.1)]

theorem sum_cells_cover_mass (p : Ω → ℝ) (cells : List (Finset Ω)) (A : Finset Ω)
    (hdis : cells.Pairwise Disjoint) (hcov : ∀ x, x ∈ A ↔ ∃ B ∈ cells, x ∈ B) :
    (cells.map (fun B => ∑ x ∈ B, p x)).sum = ∑ x ∈ A, p x := by
  rw [sum_cells_mass p cells hdis]
  congr 1
  ext x
  exact (mem_unionCells cells x).trans (hcov x).symm

theorem sum_cells_cover_event_mass (p : Ω → ℝ) (cells : List (Finset Ω)) (A : Finset Ω)
    (hdis : cells.Pairwise Disjoint) (hcov : ∀ x, x ∈ A ↔ ∃ B ∈ cells, x ∈ B)
    (E : Ω → Prop) [DecidablePred E] :
    (cells.map (fun B => ∑ x ∈ B.filter E, p x)).sum = ∑ x ∈ A.filter E, p x := by
  classical
  have hh := sum_cells_cover_mass (fun x => if E x then p x else 0) cells A hdis hcov
  simpa only [Finset.sum_filter] using hh
end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.sum_cells_cover_event_mass
