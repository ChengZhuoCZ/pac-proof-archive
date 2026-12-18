import AbsolutePaper.ChainPath
import AbsolutePaper.ChainEnergy
import AbsolutePaper.ChainPartition

namespace AbsolutePAC.Partial

open scoped BigOperators

variable {Ω I : Type*} [DecidableEq Ω] [Fintype I] [DecidableEq I]

noncomputable def stepEnergy {A : Finset Ω} (P : ℕ → CellPartition A)
    (p : Ω → ℝ) (u : Ω → I → Option Bool) (j : ℕ) (x : Ω) (i : I) : ℝ :=
  ((approximants P p u (j+1) x i).value - (approximants P p u j x i).value)^2

theorem parent_coordinate_energy {A : Finset Ω} (hA : A.Nonempty)
    (P : ℕ → CellPartition A) (h0 : P 0 = CellPartition.initial A hA)
    (child : ℕ → (C : Finset Ω) → CellPartition C) (href : ∀ j, P (j+1) = (P j).refine (child j))
    (p : Ω → ℝ) (hp : ∀ x, 0 < p x) (u : Ω → I → Option Bool)
    (j : ℕ) (i : I) (C : Finset Ω) (hC : C ∈ (P j).cells) :
    (∑ x ∈ C, p x * stepEnergy P p u j x i) ≤
      32*(∑ x ∈ C,p x)*omegaMinority p u C i := by
  classical
  obtain ⟨x0,hx0⟩ := (P j).nonempty C hC
  have hm : 0 < ∑ x ∈ C, p x := Finset.sum_pos (fun x _ => hp x) ((P j).nonempty C hC)
  have hconst (x : Ω) (hx : x ∈ C) :
      approximants P p u j x i = approximants P p u j x0 i :=
    approximants_cell_constant P child href p u j C hC x hx x0 hx0 i
  cases hs : approximants P p u j x0 i with
  | frozen v =>
    have hz (x : Ω) (hx : x ∈ C) : stepEnergy P p u j x i = 0 := by
      have hh := (hconst x hx).trans hs
      unfold stepEnergy
      change ((ChainState.advance _ _ (approximants P p u j x i)).value -
         (approximants P p u j x i).value)^2 = 0
      rw [hh]
      simp [ChainState.advance,ChainState.value]
    have hh : (∑ x ∈ C, p x * stepEnergy P p u j x i) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      simp [hz x hx]
    rw [hh]
    have hn (b : Bool) : 0 ≤ ∑ x ∈ C.filter (fun x => u x i = some b), p x :=
      Finset.sum_nonneg (fun x _ => (hp x).le)
    exact mul_nonneg (mul_nonneg (by norm_num) hm.le)
      (le_min (div_nonneg (hn _) hm.le) (div_nonneg (hn _) hm.le))
  | active s =>
    let ch := child j C
    have hmaj : s = majority (cellSignProb p u C i true) (cellSignProb p u C i false) := by
      have hh := active_has_current_majority P hA h0 p u ((P j).subset hC hx0) j i hs
      rwa [(P j).cellOf_eq hC hx0] at hh
    have hE := active_refinement_energy p (fun x => u x i) ch.cells C s
      ch.disjoint ch.cover (fun x _ => hp x) ch.nonempty
    rw [← sum_cells_cover_mass (fun x => p x * stepEnergy P p u j x i)
      ch.cells C ch.disjoint ch.cover]
    have hmap :
        (ch.cells.map (fun D => ∑ x ∈ D, p x * stepEnergy P p u j x i)) =
        ch.cells.map (fun D => (∑ x ∈ D,p x) *
          ((ChainState.advance (cellSignProb p u D i true) (cellSignProb p u D i false)
            (.active s)).value - realSign s)^2) := by
      apply List.map_congr_left
      intro D hD
      have hDn : D ∈ (P (j+1)).cells := by
        rw [href]
        exact List.mem_flatMap.mpr ⟨C,hC,hD⟩
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have hxC := ch.subset hD hx
      have hx' := (P (j+1)).cellOf_eq hDn hx
      have hh := (hconst x hxC).trans hs
      congr 1
      unfold stepEnergy
      change ((ChainState.advance (cellSignProb p u ((P (j+1)).cellOf x) i true)
        (cellSignProb p u ((P (j+1)).cellOf x) i false) (approximants P p u j x i)).value -
          (approximants P p u j x i).value)^2 = _
      rw [hx',hh]
      rfl
    rw [hmap]
    refine (show _ ≤ 32 * ∑ x ∈ C.filter (fun x => u x i = some (!s)),p x from hE).trans_eq ?_
    have ho : oppositeMass s (cellSignProb p u C i true) (cellSignProb p u C i false) =
        omegaMinority p u C i := by
      rw [hmaj,majority_opposite]
      rfl
    rw [← ho]
    cases s <;> simp [oppositeMass,cellSignProb,probabilityOf] <;> field_simp <;> ring

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.parent_coordinate_energy

namespace AbsolutePAC.Partial
open scoped BigOperators

variable {Ω I : Type*} [DecidableEq Ω] [Fintype I] [DecidableEq I]

theorem whole_layer_energy {A : Finset Ω} (hA : A.Nonempty)
    (P : ℕ → CellPartition A) (h0 : P 0 = CellPartition.initial A hA)
    (child : ℕ → (C : Finset Ω) → CellPartition C) (href : ∀ j, P (j+1) = (P j).refine (child j))
    (p : Ω → ℝ) (hp : ∀ x, 0 < p x) (hnorm : ∑ x ∈ A,p x = 1)
    (u : Ω → I → Option Bool) (j : ℕ) {E : ℝ}
    (hmin : ∀ C ∈ (P j).cells, (∑ i, omegaMinority p u C i) ≤ E) :
    (∑ x ∈ A, p x * ∑ i, stepEnergy P p u j x i) ≤ 32*E := by
  classical
  let f (x : Ω) := p x * ∑ i, stepEnergy P p u j x i
  change (∑ x ∈ A, f x) ≤ _
  rw [← sum_cells_cover_mass f (P j).cells A (P j).disjoint (P j).cover]
  calc
    _ ≤ ((P j).cells.map (fun C => (32*E)*(∑ x ∈ C,p x))).sum := by
      apply list_sum_map_le
      intro C hC
      unfold f
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hS := Finset.sum_le_sum (s := (Finset.univ : Finset I))
        (fun i _ => parent_coordinate_energy hA P h0 child href p hp u j i C hC)
      rw [← Finset.mul_sum] at hS
      have hP : 0 ≤ 32*(∑ x ∈ C,p x) :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => (hp x).le)
      refine hS.trans ?_
      calc
        _ ≤ 32*(∑ x ∈ C,p x)*E := mul_le_mul_of_nonneg_left (hmin C hC) hP
        _ = _ := by rw [← Finset.mul_sum]; ring
    _ = _ := by
      have he :
          ((P j).cells.map (fun C => (32*E)*(∑ x ∈ C,p x))) =
          (((P j).cells.map (fun C => ∑ x ∈ C,p x)).map ((32*E)*·)) := by
        simp [List.map_map,Function.comp_def]
      rw [he,list_sum_scale,sum_cells_cover_mass p (P j).cells A (P j).disjoint (P j).cover,
        hnorm,mul_one]

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.whole_layer_energy
