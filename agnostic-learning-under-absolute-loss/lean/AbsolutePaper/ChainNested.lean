import Mathlib.Algebra.BigOperators.Field
import AbsolutePaper.ChainRefinement
import AbsolutePaper.ChainMass

namespace AbsolutePAC.Partial
open scoped BigOperators

variable {Ω I : Type*} [DecidableEq Ω] [DecidableEq I] [Fintype I] [Nonempty I]

structure CellPartition (A : Finset Ω) where
  cells : List (Finset Ω)
  disjoint : cells.Pairwise Disjoint
  cover : ∀ x, x ∈ A ↔ ∃ C ∈ cells, x ∈ C
  nonempty : ∀ C ∈ cells, C.Nonempty

def CellPartition.subset {A : Finset Ω} (P : CellPartition A) {C : Finset Ω}
    (h : C ∈ P.cells) : C ⊆ A := fun x hx => (P.cover x).mpr ⟨C,h,hx⟩

def CellPartition.initial (A : Finset Ω) (hA : A.Nonempty) : CellPartition A where
  cells := [A]
  disjoint := by simp
  cover := by simp
  nonempty := by intro C h; simpa [List.mem_singleton.mp h] using hA

def CellPartition.refine {A : Finset Ω} (P : CellPartition A)
    (child : ∀ C : Finset Ω, CellPartition C) : CellPartition A where
  cells := P.cells.flatMap (fun C => (child C).cells)
  disjoint := by
    rw [List.pairwise_flatMap]
    refine ⟨fun C _ => (child C).disjoint, P.disjoint.imp ?_⟩
    intro A B h C hC D hD
    rw [Finset.disjoint_left] at h ⊢
    exact fun x hx hy => h ((child A).subset hC hx) ((child B).subset hD hy)
  cover := by
    intro x
    constructor
    · intro hx
      obtain ⟨C,hC,hxc⟩ := (P.cover x).mp hx
      obtain ⟨D,hD,hxd⟩ := ((child C).cover x).mp hxc
      exact ⟨D,List.mem_flatMap.mpr ⟨C,hC,hD⟩,hxd⟩
    · rintro ⟨D,hD,hxd⟩
      obtain ⟨C,hC,hD'⟩ := List.mem_flatMap.mp hD
      exact P.subset hC ((child C).subset hD' hxd)
  nonempty := by
    intro D hD
    obtain ⟨C,_,hD'⟩ := List.mem_flatMap.mp hD
    exact (child C).nonempty D hD'

noncomputable def probabilityOf (p : Ω → ℝ) (A C : Finset Ω) : ℝ :=
  (∑ x ∈ C, p x) / ∑ x ∈ A, p x

theorem CellPartition.probabilities_sum {A : Finset Ω} (P : CellPartition A)
    (p : Ω → ℝ) (hp : (∑ x ∈ A,p x) ≠ 0) :
    (P.cells.map (probabilityOf p A)).sum = 1 := by
  have he : P.cells.map (probabilityOf p A) =
      (P.cells.map (fun C => ∑ x ∈ C, p x)).map ((∑ x ∈ A,p x)⁻¹*·) := by
    simp [List.map_map,Function.comp_def,probabilityOf,div_eq_mul_inv,mul_comm]
  rw [he,list_sum_scale,sum_cells_cover_mass p P.cells A P.disjoint P.cover,inv_mul_cancel₀ hp]

theorem CellPartition.refinement_probabilities {A : Finset Ω} (P : CellPartition A)
    (child : ∀ C : Finset Ω, CellPartition C) (p : Ω → ℝ)
    (hp : ∀ C ∈ P.cells, (∑ x ∈ C,p x) ≠ 0) :
    ((P.refine child).cells.map (probabilityOf p A)) =
      P.cells.flatMap (fun C => ((child C).cells.map (probabilityOf p C)).map
        (probabilityOf p A C*·)) := by
  simp only [CellPartition.refine,List.map_flatMap]
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro C hC
  rw [List.map_map]
  apply List.map_congr_left
  intro D hD
  simp only [Function.comp_apply,probabilityOf]
  rw [div_mul_div_comm,mul_comm (∑ x ∈ C, p x),
    mul_div_mul_right _ _ (hp C hC)]

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.CellPartition.refinement_probabilities
