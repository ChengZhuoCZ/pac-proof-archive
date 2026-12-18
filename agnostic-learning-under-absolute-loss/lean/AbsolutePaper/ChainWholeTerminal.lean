import AbsolutePaper.ChainFrontier
import AbsolutePaper.ChainTerminalCell
import AbsolutePaper.ChainWholeEnergy

namespace AbsolutePAC.Partial
open scoped BigOperators

variable {Ω I : Type*} [DecidableEq Ω] [Fintype I] [DecidableEq I]

theorem whole_terminal_error {A : Finset Ω} (hA : A.Nonempty)
    (P : ℕ → CellPartition A) (h0 : P 0 = CellPartition.initial A hA)
    (child : ℕ → (C : Finset Ω) → CellPartition C) (href : ∀ j, P (j+1) = (P j).refine (child j))
    (p : Ω → ℝ) (hp : ∀ x, 0 < p x) (hnorm : ∑ x ∈ A,p x = 1)
    (u : Ω → I → Option Bool) (σ : Ω → I → Bool) (J : ℕ) {E : ℝ}
    (hmin : ∀ C ∈ (P J).cells, (∑ i, omegaMinority p u C i) ≤ E) :
    (∑ x ∈ A, p x * ∑ i, (score (σ x i) (u x i) -
      realSign (σ x i) * (approximants P p u J x i).value)) ≤ 2*E := by
  classical
  let cost (i : I) (x : Ω) := p x*(score (σ x i) (u x i) -
    realSign (σ x i)*(approximants P p u J x i).value)
  let budget (i : I) (x : Ω) := p x*(2*omegaMinority p u ((P J).cellOf x) i)
  have hbud (i : I) (x : Ω) (hx : x ∈ A) : 0 ≤ budget i x := by
    obtain ⟨hC,_⟩ := (P J).cellOf_spec hx
    have hm : 0 ≤ ∑ z ∈ (P J).cellOf x, p z := Finset.sum_nonneg (fun z _ => (hp z).le)
    have hh (b : Bool) : 0 ≤
        (∑ z ∈ ((P J).cellOf x).filter (fun z => u z i = some b),p z)/
          ∑ z ∈ (P J).cellOf x,p z :=
      div_nonneg (Finset.sum_nonneg fun z _ => (hp z).le) hm
    exact mul_nonneg (hp x).le (mul_nonneg (by norm_num) (le_min (hh _) (hh _)))
  have coordinate (i : I) : (∑ x ∈ A,cost i x) ≤ ∑ x ∈ A,budget i x := by
    let stop (j : ℕ) (C : Finset Ω) : Prop :=
      ∃ x ∈ C, ∃ v, approximants P p u j x i = .frozen v
    let leaves := taggedFrontier child stop J 0 A
    obtain ⟨hdis,hcov,hnon⟩ := taggedFrontier_partition child stop J 0 A hA
    have hcov' : ∀ x, x ∈ A ↔ ∃ C ∈ leaves.map Prod.snd, x ∈ C := by
      intro x
      simpa only [List.mem_map,exists_exists_and_eq_and] using hcov x
    have init : A ∈ (P 0).cells := by rw [h0]; simp [CellPartition.initial]
    rw [← sum_cells_cover_mass (cost i) _ A hdis hcov',
      ← sum_cells_cover_mass (budget i) _ A hdis hcov']
    apply list_sum_map_le
    intro D hD
    obtain ⟨⟨l,C⟩,hL,he⟩ := List.mem_map.mp hD
    change C = D at he
    subst D
    obtain ⟨hle,hC,hdepth,hparent⟩ := taggedFrontier_origin P child href stop J 0 A init (l,C) hL
    simp only [Nat.zero_add,Prod.fst,Prod.snd] at hle hC hdepth hparent
    have hm : 0 < ∑ x ∈ C,p x := Finset.sum_pos (fun x _ => hp x) ((P l).nonempty C hC)
    by_cases hs : stop l C
    · obtain ⟨x0,hx0,v,hv⟩ := hs
      have hl : (∑ x ∈ C,cost i x) ≤ 0 := by
        rcases hparent with hroot | ⟨k,B,hk,hB,hBstop,hCB⟩
        · have hz : l = 0 := congrArg Prod.fst hroot
          subst l
          simp [approximants,runChain] at hv
        · have xB := (child k B).subset hCB hx0
          have ha : ∃ s, approximants P p u k x0 i = .active s := by
            cases hh : approximants P p u k x0 i with
            | active s => exact ⟨s,rfl⟩
            | frozen w => exact False.elim (hBstop ⟨x0,xB,w,hh⟩)
          obtain ⟨s,hS⟩ := ha
          subst l
          have he := (P (k+1)).cellOf_eq hC hx0
          change ChainState.advance (cellSignProb p u ((P (k+1)).cellOf x0) i true)
            (cellSignProb p u ((P (k+1)).cellOf x0) i false) (approximants P p u k x0 i) = .frozen v at hv
          rw [he,hS] at hv
          simp only [ChainState.advance] at hv
          have hpq : cellSignProb p u C i true + cellSignProb p u C i false < 1/4 := by
            by_contra hq
            rw [if_neg hq] at hv
            contradiction
          rw [if_pos hpq] at hv
          have hv' : freeze s (oppositeMass s (cellSignProb p u C i true)
              (cellSignProb p u C i false)) = v := ChainState.frozen.inj hv
          have hval (x : Ω) (hx : x ∈ C) : (approximants P p u J x i).value = v := by
            have heq := approximants_cell_constant P child href p u (k+1) C hC x hx x0 hx0 i
            have hf : approximants P p u (k+1) x i = .frozen v := by
              rw [heq]
              change ChainState.advance (cellSignProb p u ((P (k+1)).cellOf x0) i true)
                (cellSignProb p u ((P (k+1)).cellOf x0) i false) (approximants P p u k x0 i) = _
              rw [he,hS]
              simp only [ChainState.advance,if_pos hpq,hv']
            have hf' := runChain_frozen_stays _ _ _ x i hf (J-(k+1))
            rw [Nat.add_sub_of_le hle] at hf'
            change approximants P p u J x i = .frozen v at hf'
            simp [hf',ChainState.value]
          have hf := freeze_raw_error C p (fun x => u x i) (fun x => σ x i) s
            (fun x _ => (hp x).le) hm hpq.le
          simp only [signPiece, ← show ∀ b, cellSignProb p u C i b =
            (∑ x ∈ C.filter (fun x => u x i = some b),p x)/(∑ x ∈ C,p x) from fun _ => rfl, hv'] at hf
          refine le_trans (le_of_eq ?_) hf
          apply Finset.sum_congr rfl
          intro x hx
          simp [cost,hval x hx]
      exact hl.trans (Finset.sum_nonneg (fun x hx => hbud i x ((P l).subset hC hx)))
    · have he := hdepth.resolve_right hs
      subst l
      obtain ⟨x0,hx0⟩ := (P J).nonempty C hC
      have hS : ∃ s, approximants P p u J x0 i = .active s := by
        cases hh : approximants P p u J x0 i with
        | active s => exact ⟨s,rfl⟩
        | frozen v => exact False.elim (hs ⟨x0,hx0,v,hh⟩)
      obtain ⟨s,hS⟩ := hS
      have hmaj := active_has_current_majority P hA h0 p u ((P J).subset hC hx0) J i hS
      rw [(P J).cellOf_eq hC hx0] at hmaj
      have hf := active_raw_error C p (fun x => u x i) (fun x => σ x i) s (fun x _ => (hp x).le)
      have he : (∑ x ∈ C,cost i x) =
          ∑ x ∈ C,p x*(score (σ x i) (u x i)-realSign (σ x i)*realSign s) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hh := approximants_cell_constant P child href p u J C hC x hx x0 hx0 i
        simp [cost,hh,hS,ChainState.value]
      rw [he]
      refine hf.trans_eq ?_
      have hm' : (∑ x ∈ C,budget i x) = (∑ x ∈ C,p x)*(2*omegaMinority p u C i) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x hx
        simp [budget,(P J).cellOf_eq hC hx]
      rw [hm']
      have ho : oppositeMass s (cellSignProb p u C i true) (cellSignProb p u C i false) =
          omegaMinority p u C i := by rw [hmaj,majority_opposite]; rfl
      rw [← ho]
      cases s <;> simp [oppositeMass,cellSignProb,probabilityOf] <;> field_simp <;> ring
  simp_rw [Finset.mul_sum, ← Finset.sum_comm (s := (Finset.univ : Finset I))]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => coordinate i)
  refine hsum.trans ?_
  rw [Finset.sum_comm]
  calc
    _ = ∑ x ∈ A, p x*(2*(∑ i, omegaMinority p u ((P J).cellOf x) i)) := by
      simp [budget,Finset.mul_sum,mul_assoc]
    _ ≤ ∑ x ∈ A, p x*(2*E) := by
      exact Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hmin _ ((P J).cellOf_spec hx).1) (by norm_num)) (hp x).le
    _ = _ := by rw [← Finset.sum_mul,hnorm] <;> simp

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.whole_terminal_error
