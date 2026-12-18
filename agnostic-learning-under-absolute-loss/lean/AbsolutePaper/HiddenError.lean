import AbsolutePaper.SampleDecomposition
import AbsolutePaper.RiskCorrelation

open scoped BigOperators
namespace AbsolutePAC.Lower

theorem hiddenError {I : Type*} [Fintype I] [Nonempty I] {n : ℕ} (x : Fin n → I)
    {b : I → ℝ} (hb : ∀ i, |b i| ≤ 1) {R ε δ : ℝ}
    (hR : 0 < R) (he : 0 < ε)
    (hobs : 4*R*n/(Fintype.card I:ℝ) ≤ ε/2)
    (hvar : 16*R^2/((Fintype.card I:ℝ)*ε^2) ≤ δ)
    (c : ({i // i ∈ sampledPoints x} → Bool) → I → ℝ)
    (hc : ∀ s i, |c s i| ≤ 2*R) :
    signProbability b (fun s =>
      ε ≤ |(∑ i, c (splitSigns (sampledPoints x) s).1 i * (sign (s i)-b i))/(Fintype.card I:ℝ)|) ≤ δ := by
  classical
  let A := sampledPoints x
  let D : ℝ := Fintype.card I
  have hD : 0 < D := by dsimp [D]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  let F (s : I → Bool) (i : I) := c (splitSigns A s).1 i*(sign (s i)-b i)
  have obs_bound (s : I → Bool) : |∑ i : {i // i ∈ A}, F s i| ≤ ε*D/2 := by
    have ho (i : I) : |F s i| ≤ 4*R := by
      unfold F
      rw [abs_mul]
      have hn : |sign (s i)-b i| ≤ 2 := by
        have H := abs_sub (sign (s i)) (b i)
        rw [abs_sign] at H
        linarith [hb i]
      have H := mul_le_mul (hc (splitSigns A s).1 i) hn (abs_nonneg _) (by positivity : 0 ≤ 2*R)
      linarith
    calc
      _ ≤ ∑ i : {i // i ∈ A}, |F s i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : {i // i ∈ A}, (4*R) := Finset.sum_le_sum (fun _ _ => ho _)
      _ = (A.card:ℝ)*(4*R) := by simp
      _ ≤ n*(4*R) := mul_le_mul_of_nonneg_right (by exact_mod_cast sampledPoints_card x) (by positivity)
      _ ≤ _ := by
        have H := (div_le_iff₀ hD).mp hobs
        linarith
  have var_bound (s : {i // i ∈ A} → Bool) :
      (∑ i : {i // i ∉ A}, (c s i)^2 * (1-(b i)^2)) ≤ 4*R^2*D := by
    have H (i : I) : (c s i)^2*(1-(b i)^2) ≤ 4*R^2 := calc
      _ ≤ (c s i)^2*1 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (b i)]) (sq_nonneg _)
      _ ≤ _ := by have H := pow_le_pow_left₀ (abs_nonneg _) (hc s i) 2; rw [sq_abs] at H; nlinarith
    calc
      _ ≤ ∑ _ : {i // i ∉ A}, 4*R^2 := Finset.sum_le_sum (fun _ _ => H _)
      _ = (Fintype.card {i // i ∉ A}:ℝ)*(4*R^2) := by simp
      _ ≤ _ := by
        have hh := Fintype.card_le_of_injective (fun i : {i // i ∉ A} => i.1) Subtype.val_injective
        have hc' : (Fintype.card {i // i ∉ A}:ℝ) ≤ D := by dsimp [D]; exact_mod_cast hh
        have H' := mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ 4*R^2)
        linarith
  have to_absent (s : I → Bool) (H : ε ≤ |(∑ i, F s i)/D|) :
      ε*D/2 ≤ |∑ i : {i // i ∉ A}, F s i| := by
    rw [abs_div, abs_of_pos hD] at H
    have h := (le_div_iff₀ hD).mp H
    have hs : (∑ i : {i // i ∈ A}, F s i) + (∑ i : {i // i ∉ A}, F s i) = ∑ i, F s i := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun i : I => i ∈ A)) (by simp) (F s),
        ← Finset.sum_subtype (Finset.univ.filter (fun i : I => i ∉ A)) (by simp) (F s)]
      exact Finset.sum_filter_add_sum_filter_not _ _ _
    rw [← hs] at h
    linarith [abs_add_le (∑ i : {i // i ∈ A}, F s i) (∑ i : {i // i ∉ A}, F s i), obs_bound s]
  apply le_trans _ ((absent_conditional_chebyshev A hb c (show 0 < ε*D/2 by positivity) var_bound).trans _)
  · unfold signProbability
    apply signExpectation_mono hb
    intro s
    change (if ε ≤ |(∑ i, F s i)/D| then (1:ℝ) else 0) ≤
      (if ε*D/2 ≤ |∑ i : {i // i ∉ A}, F s i| then 1 else 0)
    by_cases H : ε ≤ |(∑ i, F s i)/D|
    · rw [if_pos H, if_pos (to_absent s H)]
    · rw [if_neg H]
      split <;> norm_num
  · convert hvar using 1
    field_simp [he.ne',hD.ne'] <;> ring

#print axioms hiddenError
end AbsolutePAC.Lower
