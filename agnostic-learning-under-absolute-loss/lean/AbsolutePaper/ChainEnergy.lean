import AbsolutePaper.ChainState
import AbsolutePaper.ChainMass
import AbsolutePaper.LeafEntropy

namespace AbsolutePAC.Partial
open scoped BigOperators

variable {Ω : Type*} [DecidableEq Ω]

theorem list_sum_map_le {A : Type*} (L : List A) (f g : A → ℝ)
    (h : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    exact add_le_add (h a (by simp)) (ih (fun a ha => h a (by simp [ha])))

theorem active_refinement_energy (weights : Ω → ℝ) (u : Ω → Option Bool)
    (cells : List (Finset Ω)) (A : Finset Ω) (s : Bool)
    (hdis : cells.Pairwise Disjoint) (hcov : ∀ x, x ∈ A ↔ ∃ B ∈ cells, x ∈ B)
    (hp : ∀ x ∈ A, 0 < weights x) (hn : ∀ B ∈ cells, B.Nonempty) :
    let m (B : Finset Ω) := ∑ x ∈ B, weights x
    let p (B : Finset Ω) := m (B.filter (fun x => u x = some true))/m B
    let q (B : Finset Ω) := m (B.filter (fun x => u x = some false))/m B
    (cells.map (fun B => m B * ((ChainState.advance (p B) (q B) (.active s)).value -
      realSign s)^2)).sum ≤ 32 * ∑ x ∈ A.filter (fun x => u x = some (!s)), weights x := by
  classical
  dsimp
  calc
    _ ≤ (cells.map fun B => 32 * ∑ x ∈ B.filter (fun x => u x = some (!s)), weights x).sum := by
      apply list_sum_map_le
      intro B hB
      have hsub : B ⊆ A := fun x hx => (hcov x).mpr ⟨B,hB,hx⟩
      have hm : 0 < ∑ x ∈ B, weights x := Finset.sum_pos (fun x hx => hp x (hsub hx)) (hn B hB)
      let p := (∑ x ∈ B.filter (fun x => u x = some true), weights x) / (∑ x ∈ B, weights x)
      let q := (∑ x ∈ B.filter (fun x => u x = some false), weights x) / (∑ x ∈ B, weights x)
      have hp' : 0 ≤ p := div_nonneg
        (Finset.sum_nonneg fun x hx => (hp x (hsub (Finset.mem_filter.mp hx).1)).le) hm.le
      have hq' : 0 ≤ q := div_nonneg
        (Finset.sum_nonneg fun x hx => (hp x (hsub (Finset.mem_filter.mp hx).1)).le) hm.le
      have hb := mul_le_mul_of_nonneg_left (active_advance_sq_bound s hp' hq') hm.le
      refine hb.trans_eq ?_
      cases s <;> simp [oppositeMass,p,q] <;> field_simp <;> ring
    _ = _ := by
      have hh := sum_cells_cover_event_mass weights cells A hdis hcov (fun x => u x = some (!s))
      rw [← hh]
      have he : (cells.map (fun B => 32 * ∑ x ∈ B.filter (fun x => u x = some (!s)), weights x)) =
          (cells.map (fun B => ∑ x ∈ B.filter (fun x => u x = some (!s)), weights x)).map (32*·) := by
        simp [List.map_map,Function.comp_def]
      rw [he,list_sum_scale]

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.active_refinement_energy
