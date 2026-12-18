import CriticalEntropyFull

/- Direct comparison with the manuscript's normalized distance, using
arbitrary external centers and both boundary conventions. -/
namespace CriticalEntropy
open scoped BigOperators

theorem cover_iff_normalized {n k : ℕ} (hn : 0 < n)
    (V : Set (Fin n → ℝ)) {r : ℝ} (hr : 0 < r) (isOpen : Bool) :
    Covers V r k isOpen ↔
    ∃ z : Fin k → Fin n → ℝ, ∀ x ∈ V, ∃ j,
      let ρ := Real.sqrt ((∑ i, |x i - z j i| ^ 2) / (n : ℝ))
      if isOpen then ρ < r else ρ ≤ r := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold Covers
  cases isOpen
  · simp only [Bool.false_eq_true, if_false, sq_abs, Real.sqrt_le_left hr.le,
      div_le_iff₀ hn', mul_comm (r^2) (n:ℝ), sqEuclidean]
  · simp only [if_true, sq_abs, Real.sqrt_lt' hr,
      div_lt_iff₀ hn', mul_comm (r^2) (n:ℝ), sqEuclidean]

#print axioms cover_iff_normalized
end CriticalEntropy
