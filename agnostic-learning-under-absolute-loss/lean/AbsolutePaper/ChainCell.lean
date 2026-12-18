import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AbsolutePAC.Partial

open scoped BigOperators

variable {S : Type*} [Fintype S]

theorem uniform_cell_log_mgf (F : S → ℝ) (A : Finset S) (hA : A.Nonempty)
    (lambda B : ℝ)
    (hm : (∑ σ : S, Real.exp (lambda * F σ)) ≤
      Fintype.card S * Real.exp B) :
    lambda*((∑ σ ∈ A, F σ)/A.card) ≤
      Real.log ((Fintype.card S : ℝ)/A.card) + B := by
  classical
  have hc : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hN : 0 < (Fintype.card S : ℝ) := by
    obtain ⟨a, _⟩ := hA
    letI : Nonempty S := ⟨a⟩
    exact_mod_cast Fintype.card_pos
  let w : S → ℝ := fun _ => 1/A.card
  have hw : ∑ i ∈ A, w i = 1 := by
    simp only [w,Finset.sum_const,nsmul_eq_mul]
    field_simp
  have hJ := ConvexOn.map_sum_le convexOn_exp (t := A) (w := w)
    (p := fun s => lambda * F s) (fun _ _ => div_nonneg zero_le_one hc.le) hw
    (fun _ _ => Set.mem_univ _)
  have he : Real.exp (lambda*((∑ σ ∈ A,F σ)/A.card)) ≤
      (∑ σ ∈ A, Real.exp (lambda*F σ))/A.card := by
    simp only [smul_eq_mul,w, ← Finset.mul_sum] at hJ
    convert hJ using 1 <;> ring
  have hmono : (∑ σ ∈ A, Real.exp (lambda*F σ)) ≤ ∑ σ : S, Real.exp (lambda*F σ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)
  have hfull := he.trans (div_le_div_of_nonneg_right (hmono.trans hm) hc.le)
  have hpos : 0 < (Fintype.card S : ℝ)/A.card := div_pos hN hc
  have hrewrite : (Fintype.card S : ℝ)* Real.exp B / A.card =
      ((Fintype.card S : ℝ)/A.card)*Real.exp B := by ring
  rw [hrewrite, ← Real.exp_log hpos, ← Real.exp_add] at hfull
  exact Real.exp_le_exp.mp hfull

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.uniform_cell_log_mgf
