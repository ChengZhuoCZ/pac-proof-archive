import AbsolutePaper.ChainNested
import AbsolutePaper.ChainState

namespace AbsolutePAC.Partial

open scoped BigOperators

variable {Ω I : Type*} [DecidableEq Ω]

theorem uniqueCell_of_pairwise (cells : List (Finset Ω)) (hdis : cells.Pairwise Disjoint)
    {C D : Finset Ω} (hC : C ∈ cells) (hD : D ∈ cells) {x : Ω}
    (hxC : x ∈ C) (hxD : x ∈ D) : C = D := by
  induction cells with
  | nil => simp at hC
  | cons B L ih =>
    obtain ⟨hB,hL⟩ := List.pairwise_cons.mp hdis
    rcases List.mem_cons.mp hC with heC | htC
    · subst C
      rcases List.mem_cons.mp hD with heD | htD
      · exact heD.symm
      · exact False.elim (Finset.disjoint_left.mp (hB _ htD) hxC hxD)
    · rcases List.mem_cons.mp hD with heD | htD
      · subst D
        exact False.elim (Finset.disjoint_left.mp (hB _ htC) hxD hxC)
      · exact ih hL htC htD

noncomputable def CellPartition.cellOf {A : Finset Ω} (P : CellPartition A) (x : Ω) : Finset Ω := by
  classical
  exact if h : x ∈ A then Classical.choose ((P.cover x).mp h) else ∅

theorem CellPartition.cellOf_spec {A : Finset Ω} (P : CellPartition A) {x : Ω} (hx : x ∈ A) :
    P.cellOf x ∈ P.cells ∧ x ∈ P.cellOf x := by
  unfold CellPartition.cellOf
  rw [dif_pos hx]
  exact Classical.choose_spec ((P.cover x).mp hx)

theorem CellPartition.cellOf_eq {A : Finset Ω} (P : CellPartition A) {x : Ω} {C : Finset Ω}
    (hC : C ∈ P.cells) (hx : x ∈ C) : P.cellOf x = C := by
  obtain ⟨h₁,h₂⟩ := P.cellOf_spec (P.subset hC hx)
  exact uniqueCell_of_pairwise P.cells P.disjoint h₁ hC h₂ hx

theorem CellPartition.refine_cell_subset {A : Finset Ω} (P : CellPartition A)
    (child : ∀ C : Finset Ω, CellPartition C) {D : Finset Ω}
    (hD : D ∈ (P.refine child).cells) :
    ∃ C ∈ P.cells, D ∈ (child C).cells ∧ D ⊆ C := by
  obtain ⟨C,hC,hD'⟩ := List.mem_flatMap.mp hD
  exact ⟨C,hC,hD',(child C).subset hD'⟩

noncomputable def cellSignProb (p : Ω → ℝ) (u : Ω → I → Option Bool)
    (A : Finset Ω) (i : I) (b : Bool) : ℝ :=
  probabilityOf p A (A.filter (fun x => u x i = some b))

noncomputable def approximants {A : Finset Ω} (P : ℕ → CellPartition A)
    (p : Ω → ℝ) (u : Ω → I → Option Bool) : ℕ → Ω → I → ChainState :=
  runChain (fun i => majority (cellSignProb p u A i true) (cellSignProb p u A i false))
    (fun j x i => cellSignProb p u ((P (j+1)).cellOf x) i true)
    (fun j x i => cellSignProb p u ((P (j+1)).cellOf x) i false)

theorem approximants_cell_constant {A : Finset Ω} (P : ℕ → CellPartition A)
    (child : ℕ → (C : Finset Ω) → CellPartition C) (href : ∀ j, P (j+1) = (P j).refine (child j))
    (p : Ω → ℝ) (u : Ω → I → Option Bool) :
    ∀ (j : ℕ) (D : Finset Ω), D ∈ (P j).cells →
      ∀ x ∈ D, ∀ y ∈ D, ∀ i, approximants P p u j x i = approximants P p u j y i := by
  intro j
  induction j with
  | zero => intro D hD x hx y hy i; rfl
  | succ j ih =>
    intro D hD x hx y hy i
    have hD' := hD
    rw [href] at hD'
    obtain ⟨C,hC,_,hsub⟩ := (P j).refine_cell_subset (child j) hD'
    have he := ih C hC x (hsub hx) y (hsub hy) i
    have hx' := (P (j+1)).cellOf_eq hD hx
    have hy' := (P (j+1)).cellOf_eq hD hy
    simp only [approximants,runChain] at he ⊢
    rw [hx',hy',he]

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.approximants_cell_constant

namespace AbsolutePAC.Partial

variable {Ω I : Type*} [DecidableEq Ω]

theorem active_has_current_majority {A : Finset Ω} (P : ℕ → CellPartition A)
    (hA : A.Nonempty) (h0 : P 0 = CellPartition.initial A hA)
    (p : Ω → ℝ) (u : Ω → I → Option Bool) {x : Ω} (hx : x ∈ A)
    (j : ℕ) (i : I) {s : Bool} (h : approximants P p u j x i = .active s) :
    s = majority (cellSignProb p u ((P j).cellOf x) i true)
      (cellSignProb p u ((P j).cellOf x) i false) := by
  cases j with
  | zero =>
    have he : (P 0).cellOf x = A := by
      apply (P 0).cellOf_eq _ hx
      rw [h0]
      simp [CellPartition.initial]
    rw [he]
    simpa [approximants,runChain] using h.symm
  | succ j =>
    change ChainState.advance (cellSignProb p u ((P (j+1)).cellOf x) i true)
      (cellSignProb p u ((P (j+1)).cellOf x) i false) (approximants P p u j x i) = .active s at h
    cases hh : approximants P p u j x i with
    | frozen v => simp [ChainState.advance,hh] at h
    | active s' =>
      rw [hh] at h
      simp only [ChainState.advance] at h
      split at h
      · contradiction
      · injection h with he
        exact he.symm

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.active_has_current_majority
