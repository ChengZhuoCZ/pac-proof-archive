import AbsolutePaper.LeafEntropy
import Mathlib.Data.Fintype.BigOperators

namespace AbsolutePAC.Partial

noncomputable def entropyWeights (xs : List ℝ) : ℝ := (xs.map Real.negMulLog).sum

theorem entropyWeights_scale (p : ℝ) (xs : List ℝ) :
    entropyWeights (xs.map (p * ·)) =
      xs.sum * Real.negMulLog p + p * entropyWeights xs := by
  exact list_entropy_scale p xs

theorem entropy_refinement {A : Type*} (cells : List A) (w : A → ℝ)
    (localWeights : A → List ℝ)
    (h : ∀ a ∈ cells, (localWeights a).sum = 1) :
    entropyWeights (cells.flatMap fun a => (localWeights a).map (w a * ·)) =
      entropyWeights (cells.map w) +
        (cells.map fun a => w a * entropyWeights (localWeights a)).sum := by
  induction cells with
  | nil => simp [entropyWeights]
  | cons a l ih =>
    have ha := h a (by simp)
    have hrec := ih (fun a ha => h a (by simp [ha]))
    change entropyWeights ((localWeights a).map (w a * ·) ++
      (l.flatMap fun a => (localWeights a).map (w a * ·))) = _
    have hadd (xs ys : List ℝ) :
        entropyWeights (xs ++ ys) = entropyWeights xs + entropyWeights ys := by
      simp [entropyWeights]
    rw [hadd, entropyWeights_scale, ha, hrec]
    simp [entropyWeights]
    ring

theorem entropy_refinement_le {A : Type*} (cells : List A) (w : A → ℝ)
    (localWeights : A → List ℝ)
    (h : ∀ a ∈ cells, (localWeights a).sum = 1)
    (hw : ∀ a ∈ cells, 0 ≤ w a) (hs : (cells.map w).sum = 1)
    {E : ℝ} (he : ∀ a ∈ cells, entropyWeights (localWeights a) ≤ E) :
    entropyWeights (cells.flatMap fun a => (localWeights a).map (w a * ·)) ≤
      entropyWeights (cells.map w) + E := by
  rw [entropy_refinement cells w localWeights h]
  apply add_le_add_left
  have hmono : (cells.map fun a => w a * entropyWeights (localWeights a)).sum ≤
      (cells.map fun a => w a * E).sum := by
    clear hs h
    induction cells with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons]
      exact add_le_add (mul_le_mul_of_nonneg_left (he a (by simp)) (hw a (by simp)))
        (ih (fun a ha => hw a (by simp [ha])) (fun a ha => he a (by simp [ha])))
  have hsum : (cells.map fun a => w a * E).sum = E := by
    have hh : (cells.map fun a => w a * E) = (cells.map w).map (E * ·) := by
      simp [List.map_map,Function.comp_def,mul_comm]
    rw [hh,list_sum_scale,hs,mul_one]
  exact hmono.trans_eq hsum

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.entropy_refinement
#print axioms AbsolutePAC.Partial.entropy_refinement_le

namespace AbsolutePAC.Partial

open scoped BigOperators

theorem refinement_entropy_telescope {A : Type*} {E : ℕ → ℝ}
    (cells : ℕ → List A) (w : A → ℝ)
    (hinit : (cells 0).map w = [1]) (hs : ∀ n, ((cells n).map w).sum = 1)
    (hw : ∀ n, ∀ a ∈ cells n, 0 ≤ w a)
    (hstep : ∀ n, ∃ localW : A → List ℝ,
      (∀ a ∈ cells n, (localW a).sum = 1 ∧ entropyWeights (localW a) ≤ E n) ∧
      (cells (n+1)).map w = (cells n).flatMap (fun a => (localW a).map (w a*·))) :
    ∀ n, entropyWeights ((cells n).map w) ≤ ∑ j ∈ Finset.range n, E j := by
  intro n
  induction n with
  | zero => simp [hinit,entropyWeights]
  | succ n ih =>
    obtain ⟨localW,hl,hr⟩ := hstep n
    have h := entropy_refinement_le (cells n) w localW
      (fun a ha => (hl a ha).1) (hw n) (hs n) (fun a ha => (hl a ha).2)
    rw [hr,Finset.sum_range_succ]
    exact h.trans (add_le_add_right ih _)

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.refinement_entropy_telescope
