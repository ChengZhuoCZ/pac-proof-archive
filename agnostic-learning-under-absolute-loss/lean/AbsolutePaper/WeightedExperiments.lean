import AbsolutePaper.SignVariance

open scoped BigOperators
namespace AbsolutePAC.Lower

structure Weights (I : Type*) [Fintype I] where
  mass : I → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

noncomputable def Weights.expect {I : Type*} [Fintype I] (W : Weights I) (f : I → ℝ) :=
  ∑ i, W.mass i * f i

theorem Weights.const {I : Type*} [Fintype I] (W : Weights I) (c : ℝ) :
    W.expect (fun _ => c) = c := by unfold expect; rw [← Finset.sum_mul,W.total,one_mul]

theorem Weights.mono {I : Type*} [Fintype I] (W : Weights I) {f g : I → ℝ}
    (h : ∀ i, f i ≤ g i) : W.expect f ≤ W.expect g :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (W.nonneg i))

theorem Weights.sub {I : Type*} [Fintype I] (W : Weights I) (f g : I → ℝ) :
    W.expect (fun i => f i-g i) = W.expect f-W.expect g := by
  unfold expect
  simp_rw [mul_sub,Finset.sum_sub_distrib]

theorem Weights.smul {I : Type*} [Fintype I] (W : Weights I) (c : ℝ) (f : I → ℝ) :
    W.expect (fun i => c*f i) = c*W.expect f := by
  unfold expect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem Weights.compose_comm {I J : Type*} [Fintype I] [Fintype J]
    (P : Weights I) (Q : Weights J) (f : I → J → ℝ) :
    P.expect (fun i => Q.expect (f i)) = Q.expect (fun j => P.expect (fun i => f i j)) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem Weights.expect_finset_sum {I J : Type*} [Fintype I] (P : Weights I)
    (A : Finset J) (f : J → I → ℝ) :
    P.expect (fun i => ∑ j ∈ A, f j i) = ∑ j ∈ A, P.expect (f j) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

noncomputable def uniformWeights (I : Type*) [Fintype I] [Nonempty I] : Weights I where
  mass := fun _ => 1/(Fintype.card I:ℝ)
  nonneg := fun _ => by positivity
  total := by
    have hd : (Fintype.card I:ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card I ≠ 0)
    simp [hd]

noncomputable def signWeights {I : Type*} [Fintype I] [DecidableEq I] (b : I → ℝ)
    (hb : ∀ i, |b i| ≤ 1) : Weights (I → Bool) :=
  ⟨signMass b,signMass_nonneg hb,by convert signMass_sum b using 1; congr 1; ext; simp⟩

noncomputable def indicatorBool (E : Prop) : ℝ := by classical exact if E then 1 else 0

theorem Weights.union_bound {I : Type*} [Fintype I] (W : Weights I) (A B : I → Prop) :
    W.expect (fun i => indicatorBool (A i ∨ B i)) ≤
      W.expect (fun i => indicatorBool (A i)) + W.expect (fun i => indicatorBool (B i)) := by
  have H (i) : indicatorBool (A i ∨ B i) ≤ indicatorBool (A i) + indicatorBool (B i) := by
    classical
    by_cases hA : A i <;> by_cases hB : B i <;> simp [indicatorBool,hA,hB]
  apply (W.mono H).trans_eq
  unfold expect
  simp_rw [mul_add,Finset.sum_add_distrib]

theorem Weights.complement {I : Type*} [Fintype I] (W : Weights I) (A : I → Prop) :
    W.expect (fun i => indicatorBool (¬A i)) = 1-W.expect (fun i => indicatorBool (A i)) := by
  have H (i) : indicatorBool (¬A i) = 1-indicatorBool (A i) := by
    classical
    by_cases hA : A i <;> simp [indicatorBool,hA]
  simp only [H,W.sub,W.const]


def Weights.prod {I J : Type*} [Fintype I] [Fintype J] (P : Weights I) (Q : Weights J) :
    Weights (I × J) := by
  refine ⟨fun x => P.mass x.1*Q.mass x.2, fun x => mul_nonneg (P.nonneg _) (Q.nonneg _), ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, Q.total, mul_one]
  exact P.total

theorem Weights.prod_expect {I J : Type*} [Fintype I] [Fintype J] (P : Weights I) (Q : Weights J)
    (f : I × J → ℝ) : (P.prod Q).expect f = P.expect (fun i => Q.expect (fun j => f (i,j))) := by
  unfold expect
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  simp only [prod, mul_assoc]

theorem Weights.indicator_compare {I : Type*} [Fintype I] (P : Weights I)
    (A B : I → Prop) (H : ∀ i, A i → B i) :
    P.expect (fun i => indicatorBool (A i)) ≤ P.expect (fun i => indicatorBool (B i)) := by
  apply P.mono
  intro i
  classical
  by_cases h : A i
  · simp [indicatorBool,h,H i h]
  · simp [indicatorBool,h]
    split <;> norm_num

theorem Weights.rotated_indicator_compare {I : Type*} [Fintype I] (P : Weights I)
    (A B C : I → Prop) (H : ∀ i, A i → ¬B i → C i) :
    1 - ((1-P.expect (fun i => indicatorBool (A i))) + P.expect (fun i => indicatorBool (B i))) ≤
      P.expect (fun i => indicatorBool (C i)) := by
  have HH (i) : ¬C i → ¬A i ∨ B i := by
    classical
    intro h
    by_contra! ht
    exact h (H i ht.1 ht.2)
  have h₁ := (P.indicator_compare _ _ HH).trans (P.union_bound (fun i => ¬A i) B)
  rw [P.complement, P.complement] at h₁
  linarith

#print axioms Weights.compose_comm
#print axioms Weights.union_bound
#print axioms Weights.rotated_indicator_compare
end AbsolutePAC.Lower
