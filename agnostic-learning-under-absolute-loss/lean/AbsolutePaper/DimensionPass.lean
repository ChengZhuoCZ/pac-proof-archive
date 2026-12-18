import AbsolutePaper.ConditionalTest
import AbsolutePaper.RiskCorrelation

open scoped BigOperators
set_option maxHeartbeats 1200000
namespace AbsolutePAC.Lower

noncomputable local instance dimensionPassDecEq {I : Type*} : DecidableEq I := Classical.decEq I

theorem finite_cauchy_counts {J : Type*} [Fintype J] (k : J → ℕ) {n : ℕ} (hk : ∑ j, k j ≤ n)
    (hd : 0 < Fintype.card J) :
    (∑ j, Real.sqrt (k j : ℝ))/(Fintype.card J : ℝ) ≤
      Real.sqrt ((n:ℝ)/(Fintype.card J:ℝ)) := by
  have hd' : 0 < (Fintype.card J:ℝ) := by exact_mod_cast hd
  have hsum : (∑ j, (k j:ℝ)) ≤ n := by exact_mod_cast hk
  have H := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset J) (fun _ => (1:ℝ))
      (fun j => Real.sqrt (k j:ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Real.sq_sqrt (Nat.cast_nonneg _)] at H
  have H' := H.trans (mul_le_mul_of_nonneg_left hsum hd'.le)
  apply Real.le_sqrt_of_sq_le
  rw [div_pow]
  apply (div_le_div_iff₀ (sq_pos_of_pos hd') hd').2
  nlinarith only [mul_le_mul_of_nonneg_right H' hd'.le]

theorem group_distinct_total {J K : Type*} [Fintype J] {n : ℕ} (x : Fin n → J × K) :
    (∑ j : J, ((sampledPoints x).filter (fun i => i.1=j)).card) ≤ n := by
  classical
  calc
    _ = (sampledPoints x).card := by
      simpa using (Finset.sum_card_fiberwise_eq_card_filter (sampledPoints x)
        Finset.univ Prod.fst)
    _ ≤ _ := sampledPoints_card x

/-- Conditional on the input sequence, the testing cost of group j is the
square root of its *distinct* observations, not its number of repeated visits. -/
theorem conditional_group_gap {J K : Type*} [Fintype J] [Fintype K]
    {n : ℕ} (x : Fin n → J × K) (j : J) (θ : J → Bool)
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (v : (Fin n → Bool) → ℝ) (hv : ∀ s, |v s| ≤ 1) :
    (signExpectation (fun i : J × K => if i.1=j then β else β*sign (θ i.1))
          (fun s => v (fun r => s (x r))) -
      signExpectation (fun i : J × K => if i.1=j then -β else β*sign (θ i.1))
          (fun s => v (fun r => s (x r))))/2 ≤
      β*Real.sqrt (((sampledPoints x).filter (fun i => i.1=j)).card : ℝ) := by
  classical
  let U := sampledPoints x
  let A : Finset {i // i ∈ U} := Finset.univ.filter fun i => i.1.1=j
  let b (i : {i // i ∈ U}) : ℝ := β*sign (θ i.1.1)
  have hb (i) : |b i| ≤ 1 := by
    dsimp [b]
    rw [abs_mul,abs_sign,abs_of_nonneg hβ,mul_one]
    exact hβ'
  have hcard : A.card = (U.filter (fun i => i.1=j)).card := by
    have h : Function.Injective (fun i : {i // i ∈ U} => i.1) := Subtype.val_injective
    have e : A.image (fun i => i.1) = U.filter (fun i => i.1=j) := by
      ext i
      simp [A]
      constructor
      · rintro ⟨h,h'⟩
        exact ⟨h',h⟩
      · rintro ⟨h,h'⟩
        exact ⟨h',h⟩
    rw [← e, Finset.card_image_of_injective _ h]
  have hfun (s : J × K → Bool) : observedSign x (splitSigns U s).1 = fun i => s (x i) := rfl
  change (signExpectation (fun i : J × K => if i.1=j then β else β*sign (θ i.1))
      (fun s => v (observedSign x (splitSigns U s).1)) -
    signExpectation (fun i : J × K => if i.1=j then -β else β*sign (θ i.1))
      (fun s => v (observedSign x (splitSigns U s).1)))/2 ≤ _
  rw [signExpectation_ignore_missing U _ (fun s => v (observedSign x s)),
    signExpectation_ignore_missing U _ (fun s => v (observedSign x s))]
  rw [← hcard]
  simpa only [A,b,Finset.mem_filter,Finset.mem_univ,true_and] using group_conditioned_testing A b hb hβ hβ' (fun s => v (observedSign x s)) (fun s => hv _)

#print axioms finite_cauchy_counts
#print axioms conditional_group_gap
end AbsolutePAC.Lower
