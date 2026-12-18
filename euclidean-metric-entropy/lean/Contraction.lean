import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

namespace CriticalEntropy

/-- One coordinate of the one-sided contraction argument. -/
theorem oneSidedStep {R : Type*} [Fintype R] [Nonempty R]
    (a b : R → ℝ) (φ : ℝ → ℝ) (L : ℝ)
    (hlip : ∀ u v, |φ u - φ v| ≤ L * |u-v|) :
    (⨆ r, a r + φ (b r)) + (⨆ r, a r - φ (b r)) ≤
    (⨆ r, a r + L * b r) + (⨆ r, a r - L * b r) := by
  classical
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ (fun r : R => a r + φ (b r)) Finset.univ_nonempty
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ (fun r : R => a r - φ (b r)) Finset.univ_nonempty
  have he₁ : (⨆ r, a r + φ (b r)) = a u + φ (b u) := by
    exact le_antisymm (ciSup_le (fun r => hu r (Finset.mem_univ _))) (le_ciSup (f := fun r : R => a r + φ (b r)) (Set.finite_range _).bddAbove u)
  have he₂ : (⨆ r, a r - φ (b r)) = a v - φ (b v) := by
    exact le_antisymm (ciSup_le (fun r => hv r (Finset.mem_univ _))) (le_ciSup (f := fun r : R => a r - φ (b r)) (Set.finite_range _).bddAbove v)
  rw [he₁, he₂]
  have h := (le_abs_self (φ (b u) - φ (b v))).trans (hlip (b u) (b v))
  have hplus (r : R) : a r + L * b r ≤ (⨆ s, a s + L * b s) :=
    le_ciSup (f := fun r : R => a r + L * b r) (Set.finite_range _).bddAbove r
  have hminus (r : R) : a r - L * b r ≤ (⨆ s, a s - L * b s) :=
    le_ciSup (f := fun r : R => a r - L * b r) (Set.finite_range _).bddAbove r
  rcases le_total (b u) (b v) with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), mul_neg, mul_sub] at h
    linarith [hplus v, hminus u]
  · rw [abs_of_nonneg (sub_nonneg.mpr hle), mul_sub] at h
    linarith [hplus u, hminus v]

/-- One-sided average over all sign combinations, with an arbitrary offset. -/
noncomputable def radSup {R : Type*} [Fintype R] :
    List (R → ℝ) → (R → ℝ) → ℝ
  | [], a => ⨆ r, a r
  | b :: bs, a =>
    (radSup bs (fun r => a r + b r) + radSup bs (fun r => a r - b r))/2

theorem radSup_step {R : Type*} [Fintype R] [Nonempty R]
    (bs : List (R → ℝ)) (a b : R → ℝ) (φ : ℝ → ℝ) (L : ℝ)
    (hlip : ∀ u v, |φ u - φ v| ≤ L * |u-v|) :
    radSup bs (fun r => a r + φ (b r)) + radSup bs (fun r => a r - φ (b r)) ≤
    radSup bs (fun r => a r + L * b r) + radSup bs (fun r => a r - L * b r) := by
  induction bs generalizing a with
  | nil => exact oneSidedStep a b φ L hlip
  | cons c cs ih =>
    simp only [radSup]
    have hab : ∀ r : R, a r + φ (b r) + c r = a r + c r + φ (b r) := by intro; ring
    have hab' : ∀ r : R, a r + φ (b r) - c r = a r - c r + φ (b r) := by intro; ring
    have hac : ∀ r : R, a r - φ (b r) + c r = a r + c r - φ (b r) := by intro; ring
    have hac' : ∀ r : R, a r - φ (b r) - c r = a r - c r - φ (b r) := by intro; ring
    have hbc : ∀ r : R, a r + L * b r + c r = a r + c r + L * b r := by intro; ring
    have hbc' : ∀ r : R, a r + L * b r - c r = a r - c r + L * b r := by intro; ring
    have hcc : ∀ r : R, a r - L * b r + c r = a r + c r - L * b r := by intro; ring
    have hcc' : ∀ r : R, a r - L * b r - c r = a r - c r - L * b r := by intro; ring
    simp only [hab, hab', hac, hac', hbc, hbc', hcc, hcc']
    linarith [ih (fun r => a r + c r), ih (fun r => a r - c r)]

theorem radSup_contraction {R : Type*} [Fintype R] [Nonempty R]
    (bs : List (R → ℝ)) (a : R → ℝ) (φ : ℝ → ℝ) (L : ℝ)
    (hlip : ∀ u v, |φ u - φ v| ≤ L * |u-v|) :
    radSup (bs.map (fun b r => φ (b r))) a ≤
    radSup (bs.map (fun b r => L * b r)) a := by
  induction bs generalizing a with
  | nil => exact le_rfl
  | cons b bs ih =>
    simp only [List.map_cons, radSup]
    linarith [ih (fun r => a r + φ (b r)), ih (fun r => a r - φ (b r)),
      radSup_step (bs.map (fun b r => L * b r)) a b φ L hlip]

#print axioms oneSidedStep
#print axioms radSup_contraction
end CriticalEntropy
