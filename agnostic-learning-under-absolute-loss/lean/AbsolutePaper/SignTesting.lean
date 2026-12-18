import AbsolutePaper.SignVariance

open scoped BigOperators
namespace AbsolutePAC.Lower

noncomputable local instance signTestingDecEq {I : Type*} : DecidableEq I := Classical.decEq I

theorem affinity_signMass {I : Type*} [Fintype I] {b c : I → ℝ}
    (hb : ∀ i, |b i| ≤ 1) (hc : ∀ i, |c i| ≤ 1) :
    affinity (signMass b) (signMass c) = ∏ i, affinity (biasMass (b i)) (biasMass (c i)) := by
  classical
  unfold affinity signMass
  have hprod (s : I → Bool) (d : I → ℝ) (hd : ∀ i, |d i| ≤ 1) :
      Real.sqrt (∏ i, biasMass (d i) (s i)) = ∏ i, Real.sqrt (biasMass (d i) (s i)) := by
    have H (A : Finset I) :
        Real.sqrt (∏ i ∈ A, biasMass (d i) (s i)) = ∏ i ∈ A, Real.sqrt (biasMass (d i) (s i)) := by
      induction A using Finset.induction_on with
      | empty => simp
      | insert i A hi ih =>
        rw [Finset.prod_insert hi,Finset.prod_insert hi,Real.sqrt_mul (biasMass_nonneg (hd i) _),ih]
    exact H Finset.univ
  simp_rw [hprod _ b hb, hprod _ c hc, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

theorem affinity_bias_opposite {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) :
    affinity (biasMass β) (biasMass (-β)) = Real.sqrt (1-β^2) := by
  unfold affinity
  rw [Fintype.univ_bool, Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [biasMass,sign,Bool.false_eq_true, if_false, if_true, mul_one, mul_neg, neg_neg]
  have hp : 0 ≤ (1+β)/2 := by linarith
  have hn : 0 ≤ (1-β)/2 := by linarith
  rw [show (1+ -β)/2 = (1-β)/2 by ring]
  rw [← Real.sqrt_mul hp, ← Real.sqrt_mul hn]
  rw [show (1+β)/2*((1-β)/2) = (1-β^2)/4 by ring,
    show (1-β)/2*((1+β)/2) = (1-β^2)/4 by ring, Real.sqrt_div (by nlinarith : 0 ≤ 1-β^2)]
  rw [show Real.sqrt 4 = 2 by convert Real.sqrt_sq (show (0:ℝ) ≤ 2 by norm_num) using 1 <;> norm_num]
  norm_num

theorem opposite_sign_testing {I : Type*} [Fintype I] {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (v : (I → Bool) → ℝ) (hv : ∀ s, |v s| ≤ 1) :
    (signExpectation (fun _ => β) v - signExpectation (fun _ => -β) v)/2 ≤
      Real.sqrt (1-(1-β^2)^(Fintype.card I)) := by
  have hp : ∀ _ : I, |β| ≤ 1 := by intro i; rwa [abs_of_nonneg hβ]
  have hn : ∀ _ : I, |-β| ≤ 1 := by intro i; simpa only [abs_neg] using (hp i)
  refine (test_gap_le_tv _ _ v hv).trans ((tv_le_sqrt _ _ (signMass_nonneg hp)
    (signMass_nonneg hn) (signMass_sum _) (signMass_sum _)).trans_eq ?_)
  rw [affinity_signMass hp hn]
  simp only [affinity_bias_opposite hβ hβ', Finset.prod_const, Finset.card_univ]
  rw [← pow_mul, mul_comm (Fintype.card I) 2, pow_mul, Real.sq_sqrt (by nlinarith)]

#print axioms opposite_sign_testing
end AbsolutePAC.Lower
