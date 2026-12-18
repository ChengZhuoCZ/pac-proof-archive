import AbsolutePaper.SignExperiment

open scoped BigOperators
namespace AbsolutePAC.Lower

theorem signExpectation_finset_sum {I J : Type*} [Fintype I] (b : I → ℝ)
    (A : Finset J) (f : J → (I → Bool) → ℝ) :
    signExpectation b (fun s => ∑ j ∈ A, f j s) =
      ∑ j ∈ A, signExpectation b (f j) := by
  unfold signExpectation
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem signExpectation_const_mul {I : Type*} [Fintype I] (b : I → ℝ)
    (c : ℝ) (f : (I → Bool) → ℝ) :
    signExpectation b (fun s => c * f s) = c * signExpectation b f := by
  unfold signExpectation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem signVariance {I : Type*} [Fintype I] (b c : I → ℝ) :
    signExpectation b (fun s => (∑ i, c i*(sign (s i)-b i))^2) =
      ∑ i, c i^2 * (1-(b i)^2) := by
  classical
  have hsq (s : I → Bool) : (∑ i, c i*(sign (s i)-b i))^2 =
      ∑ i, ∑ j, (c i*(sign (s i)-b i))*(c j*(sign (s j)-b j)) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [hsq, signExpectation_finset_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hp (j : I) : signExpectation b
      (fun s => (c i * (sign (s i)-b i)) * (c j * (sign (s j)-b j))) =
      (c i*c j) * signExpectation b (fun s => (sign (s i)-b i)*(sign (s j)-b j)) := by
    rw [← signExpectation_const_mul]
    congr 1
    funext s
    ring
  simp_rw [hp]
  rw [Finset.sum_eq_single i]
  · rw [show (fun s : I → Bool => (sign (s i)-b i)*(sign (s i)-b i)) =
      (fun s => (sign (s i)-b i)^2) by funext s; ring,
      signExpectation_coordinate b i (fun s => (sign s-b i)^2), biasMass_centered_sq, pow_two]
    ring
  · intro j _ hji
    rw [signExpectation_two b hji.symm (fun s => sign s-b i) (fun s => sign s-b j), biasMass_centered, biasMass_centered, mul_zero, mul_zero]
  · simp

noncomputable def signProbability {I : Type*} [Fintype I] (b : I → ℝ)
    (E : (I → Bool) → Prop) : ℝ := by
  classical
  exact signExpectation b (fun s => if E s then 1 else 0)

theorem signChebyshev {I : Type*} [Fintype I] {b : I → ℝ}
    (hb : ∀ i, |b i| ≤ 1) (c : I → ℝ) {r : ℝ} (hr : 0 < r) :
    signProbability b (fun s => r ≤ |∑ i, c i*(sign (s i)-b i)|) ≤
      (∑ i, c i^2 * (1-(b i)^2))/r^2 := by
  classical
  rw [← signVariance b c, signProbability]
  apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
  rw [mul_comm, ← signExpectation_const_mul]
  apply signExpectation_mono hb
  intro s
  split
  · rename_i h
    have H := pow_le_pow_left₀ hr.le h 2
    rw [sq_abs] at H
    simpa using H
  · simp [sq_nonneg]

#print axioms signVariance
#print axioms signChebyshev
end AbsolutePAC.Lower
