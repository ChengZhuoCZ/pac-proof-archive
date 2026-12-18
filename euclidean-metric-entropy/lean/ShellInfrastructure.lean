import GapScalarEstimate
import SauerPrefixKernel
import IntegerReduction
import Mathlib.Data.Fintype.Sigma

-- Source module GapShell

open scoped BigOperators
namespace CriticalEntropy

noncomputable def farFlag (x y : ℤ) : ℝ := if 2 ≤ |x-y| then 1 else 0

theorem farPair_gap_weighted (k x y : ℤ) :
    farPair x y ≤ 3*(gap k x+gap k y)*farFlag x y := by
  by_cases h : 2 ≤ |x-y|
  · have h' : (2:ℝ) ≤ ((|x-y|:ℤ):ℝ) := by exact_mod_cast h
    rw [abs_int_to_real,Int.cast_sub] at h'
    have hsq : 4 ≤ ((x:ℝ)-y)^2 := by
      have hp : 0 ≤ |(x:ℝ)-y|+2 := by positivity
      nlinarith only [mul_nonneg (sub_nonneg.mpr h') hp,sq_abs ((x:ℝ)-y)]
    simp only [farPair,farFlag,h,if_true,mul_one]
    rw [gap_eq_sq,gap_eq_sq]
    nlinarith only [hsq,sq_nonneg ((x:ℝ)+(y:ℝ)-2*(k+1/2:ℝ))]
  · simp [farPair,farFlag,h]

theorem FiniteLaw.E₂_swap {R : Type*} [Fintype R] (P : FiniteLaw R) (f : R → R → ℝ) :
    P.E₂ (fun x y => f y x) = P.E₂ f := by
  unfold FiniteLaw.E₂ FiniteLaw.E
  simp_rw [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [mul_comm (P.w _) (P.w _)]

theorem coordinate_pair_bound {R : Type*} [Fintype R] (Q : FiniteLaw R) (f : R → ℤ) (k : ℤ) :
    Q.E₂ (fun x y => farPair (f x) (f y)) ≤
      6*Q.E₂ (fun x y => gap k (f x)*farFlag (f x) (f y)) := by
  let u (x y : R) := gap k (f x)*farFlag (f x) (f y)
  have h := Q.E₂_mono (fun x y => farPair_gap_weighted k (f x) (f y))
  have eq (x y : R) : 3*(gap k (f x)+gap k (f y))*farFlag (f x) (f y) =
      3*(u x y+u y x) := by
    unfold u
    have hc : farFlag (f y) (f x) = farFlag (f x) (f y) := by
      unfold farFlag
      rw [abs_sub_comm]
    rw [hc]
    ring
  simp_rw [eq] at h
  have hEq : Q.E₂ (fun i j => 3*(u i j+u j i)) =
      6*Q.E₂ u := by
    unfold FiniteLaw.E₂
    simp_rw [Q.E_smul,Q.E_add]
    have hs := Q.E₂_swap u
    unfold FiniteLaw.E₂ at hs
    linarith
  exact h.trans_eq hEq

#print axioms coordinate_pair_bound

theorem shell_disagreement_conversion {R : Type*} [Fintype R] (Q : FiniteLaw R)
    (G : R → ℝ) (F : R → R → ℝ) (a θ : ℝ)
    (hG : ∀ x, a < G x ∧ G x ≤ 2*a) (ha : 0 < a) (hF : ∀ x y, 0 ≤ F x y)
    (hsmall : Q.E₂ (fun x y => F x y/(2*G x)) ≤ θ) :
    Q.E₂ F ≤ 4*a*θ := by
  have hm : Q.E₂ F ≤ Q.E₂ (fun x y => (4*a)*(F x y/(2*G x))) := by
    apply Q.E₂_mono
    intro x y
    have hg : 0 < 2*G x := by linarith [(hG x).1]
    have hrat : 1 ≤ (4*a)/(2*G x) := (le_div_iff₀ hg).mpr (by linarith [(hG x).2])
    have hh := mul_le_mul_of_nonneg_left hrat (hF x y)
    rw [mul_one] at hh
    convert hh using 1 <;> ring
  have hs : Q.E₂ (fun x y => (4*a)*(F x y/(2*G x))) =
      (4*a)*Q.E₂ (fun x y => F x y/(2*G x)) := by
    unfold FiniteLaw.E₂
    simp_rw [Q.E_smul]
  rw [hs] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left hsmall (by positivity))

theorem absorbed_gap_bound {G D J S lam : ℝ}
    (hlam : 0 < lam)
    (h : G ≤ D/16+lam*(J+S))
    (hJ : J ≤ G/(2*lam)+S) :
    G ≤ D/8+4*lam*S := by
  have hh := mul_le_mul_of_nonneg_left hJ hlam.le
  have he : lam*(G/(2*lam)) = G/2 := by
    field_simp
    <;> ring
  rw [mul_add,he] at hh
  linarith

#print axioms shell_disagreement_conversion
#print axioms absorbed_gap_bound
end CriticalEntropy

-- Source module GapTests

namespace CriticalEntropy

def chooseGapTest {A : Type*} (B : ℕ) (x : A → ℕ) (i : A) (up : Bool) :
    Option (A × ℕ) × Bool :=
  if up then
    if 1 ≤ x i-1 ∧ x i-1 < B then (some (i,x i-1), true) else (none,true)
  else
    if x i+1 < B then (some (i,x i+1), false) else (none,true)

theorem gap_test_consistent {A : Type*} (B : ℕ) (x : A → ℕ) (i : A) (up : Bool) :
    realizes x (chooseGapTest B x i up).1 (chooseGapTest B x i up).2 := by
  cases up <;> simp only [chooseGapTest, Bool.false_eq_true, if_false, if_true]
  · split <;> simp [realizes]
  · split
    · rename_i h
      simp [realizes]
      omega
    · simp [realizes]

theorem gap_plus_conflict {A : Type*} (B : ℕ) (x y : A → ℕ) (i : A)
    (hB : x i ≤ B) :
    realizes y (chooseGapTest B x i true).1 (!(chooseGapTest B x i true).2) ↔
      y i+2 ≤ x i := by
  unfold chooseGapTest
  simp only [if_true]
  split
  · rename_i h
    simp [realizes]
    omega
  · rename_i h
    simp [realizes]
    omega

theorem gap_minus_conflict {A : Type*} (B : ℕ) (x y : A → ℕ) (i : A)
    (hB : y i ≤ B) :
    realizes y (chooseGapTest B x i false).1 (!(chooseGapTest B x i false).2) ↔
      x i+2 ≤ y i := by
  unfold chooseGapTest
  simp only [Bool.false_eq_true, if_false]
  split
  · simp [realizes]
    omega
  · rename_i h
    simp [realizes]
    omega

#print axioms gap_test_consistent
#print axioms gap_plus_conflict
#print axioms gap_minus_conflict
end CriticalEntropy

-- Source module LawPush

open scoped BigOperators
namespace CriticalEntropy.FiniteLaw

variable {U V : Type*} [Fintype U] [Fintype V]

noncomputable def point (x : U) : FiniteLaw U := by
  classical
  refine ⟨fun y => if y = x then 1 else 0, ?_, ?_⟩
  · intro y
    change 0 ≤ (if y = x then (1:ℝ) else 0)
    split <;> norm_num
  · simp

theorem point_E (u : U) (f : U → ℝ) : (point u).E f = f u := by
  classical
  simp [point,E,ite_mul]

noncomputable def push (P : FiniteLaw U) (f : U → V) : FiniteLaw V :=
  P.observe (fun u => point (f u))

theorem observe_E (P : FiniteLaw U) (K : U → FiniteLaw V) (f : V → ℝ) :
    (P.observe K).E f = P.E (fun u => (K u).E f) := by
  simpa only [E_const] using P.posterior_expectation_joint K (fun _ v => f v)

theorem push_E (P : FiniteLaw U) (f : U → V) (g : V → ℝ) :
    (P.push f).E g = P.E (fun x => g (f x)) := by
  rw [push,observe_E]
  simp_rw [point_E]

noncomputable def product (P : FiniteLaw U) (Q : FiniteLaw V) : FiniteLaw (U × V) where
  w := fun x => P.w x.1 * Q.w x.2
  w_nonneg := fun x => mul_nonneg (P.w_nonneg _) (Q.w_nonneg _)
  w_sum := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, Q.w_sum,mul_one]; exact P.w_sum

theorem product_E (P : FiniteLaw U) (Q : FiniteLaw V) (f : U → V → ℝ) :
    (P.product Q).E (fun x => f x.1 x.2) = P.E (fun u => Q.E (f u)) := by
  unfold E product
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum,mul_assoc]

#print axioms push_E
#print axioms product_E
end CriticalEntropy.FiniteLaw

-- Source module LawMass

open scoped BigOperators
namespace CriticalEntropy.FiniteLaw

noncomputable def mass {ι : Type*} [Fintype ι] (P : FiniteLaw ι)
    (A : Finset ι) : ℝ := ∑ i ∈ A, P.w i

theorem mass_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : FiniteLaw ι) (A : Finset ι) :
    P.E (fun i => if i ∈ A then 1 else 0) = P.mass A := by
  unfold E mass
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  simp

theorem markov {ι : Type*} [Fintype ι] (P : FiniteLaw ι) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) {r : ℝ} (hr : 0 < r) :
    P.mass (Finset.univ.filter (fun i => r < a i)) ≤ P.E a / r := by
  classical
  let A := Finset.univ.filter (fun i => r < a i)
  change P.mass A ≤ _
  rw [← P.mass_indicator, le_div_iff₀ hr, mul_comm, ← P.E_smul]
  apply P.E_mono
  intro i
  by_cases hi : i ∈ A
  · have hh : r < a i := (Finset.mem_filter.mp hi).2
    simpa [hi] using hh.le
  · simpa [hi] using ha i

#print axioms markov

theorem mass_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : FiniteLaw ι) (A : Finset ι) : P.mass Aᶜ = 1-P.mass A := by
  have hEq : (fun i => if i ∈ Aᶜ then (1:ℝ) else 0) =
    (fun i => 1-(if i ∈ A then (1:ℝ) else 0)) := by
    funext i
    by_cases h : i ∈ A <;> simp [h]
  rw [← P.mass_indicator, hEq, P.E_sub, P.E_const, P.mass_indicator]

theorem mass_mono_weight {ι : Type*} [Fintype ι]
    (P Q : FiniteLaw ι) (A : Finset ι) (c : ℝ)
    (h : ∀ i, P.w i ≤ c*Q.w i) : P.mass A ≤ c*Q.mass A := by
  unfold mass
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => h i)

theorem high_mass_of_mean_bound {ι : Type*} [Fintype ι]
    (P : FiniteLaw ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    {v r : ℝ} (hr : 0 < r) (hmean : P.E a ≤ v) :
    1-v/r ≤ P.mass (Finset.univ.filter (fun i => a i ≤ r)) := by
  classical
  let B := Finset.univ.filter (fun i => r < a i)
  have hB : Bᶜ = Finset.univ.filter (fun i => a i ≤ r) := by
    ext i
    simp [B,not_lt]
  have hMark : P.mass B ≤ v/r := (P.markov a ha hr).trans (div_le_div_of_nonneg_right hmean hr.le)
  rw [← hB,P.mass_compl]
  linarith

#print axioms high_mass_of_mean_bound
end CriticalEntropy.FiniteLaw

-- Source module LawCondition

open scoped BigOperators
namespace CriticalEntropy.FiniteLaw
variable {U : Type*} [Fintype U] [DecidableEq U]

noncomputable def onEvent (P : FiniteLaw U) (A : Finset U) (hp : 0 < P.mass A) :
    FiniteLaw U where
  w := fun u => if u ∈ A then P.w u/P.mass A else 0
  w_nonneg := by
    intro u
    split
    · exact div_nonneg (P.w_nonneg u) hp.le
    · norm_num
  w_sum := by
    rw [← Finset.sum_filter]
    rw [show (Finset.univ.filter fun u => u ∈ A) = A by ext u; simp]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    change P.mass A*(P.mass A)⁻¹=1
    exact mul_inv_cancel₀ hp.ne'

theorem onEvent_support (P : FiniteLaw U) (A : Finset U) (hp : 0 < P.mass A)
    (u : U) (hu : 0 < (P.onEvent A hp).w u) : u ∈ A := by
  by_contra hn
  simp [onEvent,hn] at hu

theorem onEvent_density (P : FiniteLaw U) (A : Finset U) (hp : 0 < P.mass A) (u : U) :
    (P.onEvent A hp).w u ≤ (P.mass A)⁻¹*P.w u := by
  by_cases h : u ∈ A
  · simp [onEvent,h,div_eq_mul_inv,mul_comm]
  · simp [onEvent,h,mul_nonneg (inv_nonneg.mpr hp.le) (P.w_nonneg u)]

theorem onEvent_mass_full (P : FiniteLaw U) (A : Finset U) (hp : 0 < P.mass A) :
    (P.onEvent A hp).mass A = 1 := by
  unfold mass
  simp_rw [onEvent]
  have he (u : U) (hu : u ∈ A) :
      (if u ∈ A then P.w u/P.mass A else 0) = P.w u/P.mass A := if_pos hu
  rw [Finset.sum_congr rfl he]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  change P.mass A*(P.mass A)⁻¹=1
  exact mul_inv_cancel₀ hp.ne'

#print axioms onEvent_support
#print axioms onEvent_density
end CriticalEntropy.FiniteLaw

-- Source module PosteriorDomination

open scoped BigOperators
namespace CriticalEntropy.FiniteLaw

variable {X O : Type*} [Fintype X] [Fintype O]

theorem posterior_domination (P : FiniteLaw X) (K : X → FiniteLaw O) (ref : FiniteLaw O)
    (o : O) {A ε : ℝ} (hε : 0 < ε)
    (ho : 0 < P.marginal K o) (ht : ε*ref.w o ≤ P.marginal K o)
    (hK : ∀ x, (K x).w o ≤ A*ref.w o) (hA : 0 ≤ A) :
    ∀ x, (P.posterior K o).w x ≤ (A/ε)*P.w x := by
  intro x
  have hRatio : (K x).w o ≤ (A/ε)*P.marginal K o := by
    have hN := mul_nonneg hA (inv_nonneg.mpr hε.le)
    have hMul := mul_le_mul_of_nonneg_left ht (show 0 ≤ A/ε by positivity)
    have hEq : A/ε*(ε*ref.w o) = A*ref.w o := by
      rw [← mul_assoc, div_mul_cancel₀ _ hε.ne']
    rw [hEq] at hMul
    exact (hK x).trans hMul
  apply le_of_mul_le_mul_left ?_ ho
  rw [posterior_weight_bayes]
  have hh := mul_le_mul_of_nonneg_left hRatio (P.w_nonneg x)
  linarith only [hh]

theorem atypical_mass {O : Type*} [Fintype O] (Q ref : FiniteLaw O)
    {ε : ℝ} (hε : 0 ≤ ε) :
    Q.mass (Finset.univ.filter (fun o => Q.w o < ε*ref.w o)) ≤ ε := by
  classical
  let S := Finset.univ.filter (fun o => Q.w o < ε*ref.w o)
  have h₁ : Q.mass S ≤ ε*ref.mass S := by
    unfold mass
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun o ho => (Finset.mem_filter.mp ho).2.le)
  have h₂ : ref.mass S ≤ 1 := by
    rw [← ref.w_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun o _ _ => ref.w_nonneg o)
  exact h₁.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h₂ hε)

#print axioms posterior_domination
#print axioms atypical_mass
end CriticalEntropy.FiniteLaw

-- Source module BoundedRows

namespace CriticalEntropy

/-- A bounded integer class is a finite row type without any dependence on its enumeration. -/
theorem boundedRows_finite {ι : Type*} [Fintype ι] (W : Set (ι → ℕ)) (B : ℕ)
    (hW : ∀ x ∈ W, ∀ i, x i ≤ B) : Finite W := by
  classical
  let e : W → ι → Fin (B+1) := fun x i => ⟨x.1 i, Nat.lt_succ_of_le (hW x.1 x.2 i)⟩
  have he : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    funext i
    exact congrArg (fun f => ((f i):ℕ)) h
  exact Finite.of_injective e he

noncomputable def boundedRows_fintype {ι : Type*} [Fintype ι] (W : Set (ι → ℕ)) (B : ℕ)
    (hW : ∀ x ∈ W, ∀ i, x i ≤ B) : Fintype W :=
  @Fintype.ofFinite W (boundedRows_finite W B hW)

#print axioms boundedRows_finite
end CriticalEntropy

-- Source module GapKernel

open scoped BigOperators
namespace CriticalEntropy
attribute [local instance] Classical.propDecidable

noncomputable def fairBool : FiniteLaw Bool where
  w := fun _ => 1/2
  w_nonneg := by intro; norm_num
  w_sum := by simp [Finset.sum_const, Fintype.card_bool]

theorem fairBool_E (f : Bool → ℝ) : fairBool.E f = (f false+f true)/2 := by
  simp [FiniteLaw.E,fairBool,Fintype.sum_bool]
  ring

noncomputable def gapCoord {A : Type*} [Fintype A] (k x : A → ℤ)
    (hs : 0 < ∑ i, gap (k i) (x i)) : FiniteLaw A where
  w := fun i => gap (k i) (x i)/(∑ j, gap (k j) (x j))
  w_nonneg := fun i => div_nonneg (gap_nonneg _ _) hs.le
  w_sum := by
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul,mul_inv_cancel₀ hs.ne']

theorem gapCoord_E {A : Type*} [Fintype A] (k x : A → ℤ)
    (hs : 0 < ∑ i, gap (k i) (x i)) (f : A → ℝ) :
    (gapCoord k x hs).E f = (∑ i, gap (k i) (x i)*f i)/(∑ i, gap (k i) (x i)) := by
  unfold gapCoord FiniteLaw.E
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

def encodeGapTest {A : Type*} (B : ℕ) (p : Option (A × ℕ) × Bool) :
    Option (A × Fin (B+1)) × Bool :=
  (p.1.bind (fun (i,t) => if h : t < B+1 then some (i,⟨t,h⟩) else none), p.2)

def decodeGapTest {A : Type*} {B : ℕ} (t : Option (A × Fin (B+1))) : Option (A × ℕ) :=
  t.map (fun (i,j) => (i,j.val))

theorem chooseGapTest_encode_decode {A : Type*} (B : ℕ) (x : A → ℕ) (i : A) (b : Bool) :
    decodeGapTest (encodeGapTest B (chooseGapTest B x i b)).1 =
      (chooseGapTest B x i b).1 := by
  cases b
  · by_cases h : x i+1 < B
    · have hh : x i+1 < B+1 := by omega
      simp [chooseGapTest,h,decodeGapTest,encodeGapTest,hh]
    · simp [chooseGapTest,h,decodeGapTest,encodeGapTest]
  · by_cases h : 1 ≤ x i-1 ∧ x i-1 < B
    · have hh : x i-1 < B+1 := by omega
      simp [chooseGapTest,h,decodeGapTest,encodeGapTest,hh]
    · simp [chooseGapTest,h,decodeGapTest,encodeGapTest]

theorem encodeGapTest_snd {A : Type*} (B : ℕ) (p : Option (A × ℕ) × Bool) :
    (encodeGapTest B p).2 = p.2 := rfl

noncomputable def gapKernel {A : Type*} [Fintype A] [DecidableEq A]
    (B : ℕ) (k : A → ℤ) (x : A → ℕ) (hs : 0 < ∑ i, gap (k i) (x i:ℤ)) :
    FiniteLaw (Option (A × Fin (B+1)) × Bool) :=
  ((gapCoord k (fun i => (x i:ℤ)) hs).product fairBool).push
    (fun p => encodeGapTest B (chooseGapTest B x p.1 p.2))

theorem coordinate_opposite_sum {A : Type*} (B : ℕ) (x y : A → ℕ) (i : A)
    (hx : x i ≤ B) (hy : y i ≤ B) :
    (if realizes y (chooseGapTest B x i false).1 (!(chooseGapTest B x i false).2)
      then (1:ℝ) else 0) +
    (if realizes y (chooseGapTest B x i true).1 (!(chooseGapTest B x i true).2)
      then (1:ℝ) else 0) =
      farFlag (x i:ℤ) (y i:ℤ) := by
  rw [gap_plus_conflict B x y i hx,gap_minus_conflict B x y i hy]
  unfold farFlag
  by_cases hxy : (x i:ℤ)-(y i:ℤ) ≤ 0
  · rw [abs_of_nonpos hxy]
    have h2 : ¬y i+2 ≤ x i := by omega
    have e : (2:ℤ) ≤ (y i:ℤ)-(x i:ℤ) ↔ x i+2 ≤ y i := by omega
    simp [h2,e]
  · rw [abs_of_nonneg (lt_of_not_ge hxy).le]
    have h1 : ¬x i+2 ≤ y i := by omega
    have e : (2:ℤ) ≤ (x i:ℤ)-(y i:ℤ) ↔ y i+2 ≤ x i := by omega
    simp [h1,e]

theorem gapKernel_opposite {A : Type*} [Fintype A] [DecidableEq A]
    (B : ℕ) (k : A → ℤ) (x y : A → ℕ) (hs : 0 < ∑ i, gap (k i) (x i:ℤ))
    (hx : ∀ i, x i ≤ B) (hy : ∀ i, y i ≤ B) :
    (gapKernel B k x hs).E (fun p => if realizes y (decodeGapTest p.1) (!p.2) then (1:ℝ) else 0) =
      (∑ i, gap (k i) (x i:ℤ)*farFlag (x i:ℤ) (y i:ℤ)) /
        (2 * ∑ i, gap (k i) (x i:ℤ)) := by
  unfold gapKernel
  rw [FiniteLaw.push_E]
  simp only [chooseGapTest_encode_decode, encodeGapTest_snd]
  rw [FiniteLaw.product_E _ _ (fun i b => if realizes y (chooseGapTest B x i b).1
    (!(chooseGapTest B x i b).2) then (1:ℝ) else 0)]
  simp_rw [fairBool_E]
  simp_rw [fun i => coordinate_opposite_sum B x y i (hx i) (hy i)]
  rw [gapCoord_E]
  simp only [div_eq_mul_inv,mul_assoc,← Finset.sum_mul,mul_inv_rev]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  ring

#print axioms gapKernel_opposite
end CriticalEntropy

-- Source module VarianceFloor

open scoped BigOperators
namespace CriticalEntropy.FiniteLaw

theorem variance_floor_of_small_ball {ι : Type*} [Fintype ι]
    (P Q : FiniteLaw ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    {τ L R : ℝ} (hτ : 0 < τ) (hτ' : τ < 1/8)
    (hscale : Real.exp (-2*R) ≤ 2*τ)
    (hdom : ∀ i, Q.w i ≤ Real.exp (L*R)*P.w i)
    (hsmall : P.mass (Finset.univ.filter (fun i => a i ≤ 1/4+2*τ)) <
      Real.exp (-(L+2)*R)) :
    1/4+τ < Q.E a := by
  by_contra! hvar
  have hp : 0 < 1/4+2*τ := by positivity
  have h1 := Q.high_mass_of_mean_bound a ha hp hvar
  have h2 : 2*τ ≤ 1-(1/4+τ)/(1/4+2*τ) := by
    rw [le_sub_comm, div_le_iff₀ hp]
    nlinarith [mul_nonneg hτ.le (show 0 ≤ 1/8-τ by linarith)]
  have h3 := Q.mass_mono_weight P (Finset.univ.filter (fun i => a i ≤ 1/4+2*τ))
    (Real.exp (L*R)) hdom
  have hex : Real.exp (L*R) * Real.exp (-(L+2)*R) = Real.exp (-2*R) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h4 := mul_lt_mul_of_pos_left hsmall (Real.exp_pos (L*R))
  rw [hex] at h4
  exact (not_lt_of_ge (hscale.trans (h2.trans (h1.trans h3)))) h4

#print axioms variance_floor_of_small_ball
end CriticalEntropy.FiniteLaw

-- Source module UniformSampling

open scoped BigOperators
namespace CriticalEntropy.FiniteLaw
variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq I]

noncomputable def uniform (h : 0 < Fintype.card U) : FiniteLaw U where
  w := fun _ => ((Fintype.card U:ℝ))⁻¹
  w_nonneg := by intro; positivity
  w_sum := by
    have hp : (0:ℝ) < Fintype.card U := by exact_mod_cast h
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ hp.ne'

theorem uniform_E (h : 0 < Fintype.card U) (f : U → ℝ) :
    (uniform h).E f = (∑ x, f x)/(Fintype.card U:ℝ) := by
  unfold E uniform
  simp only [← Finset.mul_sum,div_eq_mul_inv,mul_comm]
  rw [← Finset.sum_mul]

theorem iid_exp_sum (Q : FiniteLaw U) (f : U → ℝ) :
    (pi (κ := I) (fun _ => Q)).E (fun x => Real.exp (∑ i, f (x i))) =
      (Q.E (fun u => Real.exp (f u)))^Fintype.card I := by
  simp only [Real.exp_sum]
  exact pi_E_iid_product (κ := I) Q (fun u => Real.exp (f u))

theorem union_mass_le {κ : Type*} [Fintype κ] [DecidableEq U]
    (P : FiniteLaw U) (A : κ → Finset U) :
    P.mass (Finset.univ.biUnion A) ≤ ∑ i, P.mass (A i) := by
  classical
  simp_rw [← P.mass_indicator, E]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_left _ (P.w_nonneg u)
  by_cases hu : u ∈ Finset.univ.biUnion A
  · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hu
    simp only [if_pos hu]
    exact le_trans (by simp [hi])
      (Finset.single_le_sum (fun j _ => by split <;> norm_num) (Finset.mem_univ i))
  · simp only [if_neg hu]
    exact Finset.sum_nonneg (fun j _ => by split <;> norm_num)

#print axioms iid_exp_sum
#print axioms union_mass_le
end CriticalEntropy.FiniteLaw

-- Source module ExponentialSampling

open scoped BigOperators
namespace CriticalEntropy.FiniteLaw
variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq I]

theorem mass_le_exp_moment {U : Type*} [Fintype U] (Q : FiniteLaw U)
    (f : U → ℝ) (t : ℝ) :
    Q.mass (Finset.univ.filter (fun u => t ≤ f u)) ≤
      Real.exp (-t)*Q.E (fun u => Real.exp (f u)) := by
  classical
  let A := Finset.univ.filter (fun u => t ≤ f u)
  change Q.mass A ≤ _
  rw [← Q.mass_indicator,← Q.E_smul]
  apply Q.E_mono
  intro u
  by_cases hu : u ∈ A
  · have hf : t ≤ f u := (Finset.mem_filter.mp hu).2
    rw [if_pos hu, ← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  · rw [if_neg hu]
    positivity

theorem iid_upper_tail_exp (Q : FiniteLaw U) (f : U → ℝ) (t : ℝ) :
    (pi (κ := I) (fun _ => Q)).mass
      (Finset.univ.filter (fun w : I → U => t ≤ ∑ i, f (w i))) ≤
      Real.exp (-t)*(Q.E (fun u => Real.exp (f u)))^Fintype.card I := by
  have h := (pi (κ := I) (fun _ => Q)).mass_le_exp_moment (fun w => ∑ i, f (w i)) t
  rw [iid_exp_sum] at h
  exact h

theorem iid_lower_tail_exp (Q : FiniteLaw U) (f : U → ℝ) (t : ℝ) :
    (pi (κ := I) (fun _ => Q)).mass
      (Finset.univ.filter (fun w : I → U => (∑ i, f (w i)) ≤ t)) ≤
      Real.exp t*(Q.E (fun u => Real.exp (-f u)))^Fintype.card I := by
  have h := iid_upper_tail_exp (I := I) Q (fun u => -f u) (-t)
  simpa [Finset.sum_neg_distrib,neg_le_neg_iff] using h

#print axioms iid_lower_tail_exp
#print axioms iid_upper_tail_exp
end CriticalEntropy.FiniteLaw

-- Source module CoordinateCells

namespace CriticalEntropy

theorem exists_cell {B : ℕ} (hB : 0 < B) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ B) :
    ∃ k : ℤ, 0 ≤ k ∧ k < (B:ℤ) ∧ (k:ℝ) ≤ u ∧ u ≤ (k:ℝ)+1 := by
  by_cases hu : u < (B:ℝ)
  · refine ⟨⌊u⌋, Int.floor_nonneg.mpr h0, ?_, Int.floor_le _, (Int.lt_floor_add_one u).le⟩
    have hh : (⌊u⌋:ℝ) < (B:ℝ) := (Int.floor_le u).trans_lt hu
    exact_mod_cast hh
  · have hu' : u = (B:ℝ) := le_antisymm h1 (le_of_not_gt hu)
    have hh : 0 < (B:ℤ) := by exact_mod_cast hB
    refine ⟨(B:ℤ)-1, by omega, by omega, ?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith

theorem coordinate_cells {A : Type*} {B : ℕ} (hB : 0 < B) (u : A → ℝ)
    (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ B) :
    ∃ k : A → ℤ, ∀ i, 0 ≤ k i ∧ k i < (B:ℤ) ∧ (k i:ℝ) ≤ u i ∧ u i ≤ (k i:ℝ)+1 := by
  classical
  choose k hk using fun i => exists_cell hB (hu0 i) (hu1 i)
  exact ⟨k,hk⟩

#print axioms coordinate_cells
end CriticalEntropy

-- Source module StrictTestBounds

namespace CriticalEntropy

theorem strictShatter_admissible {ι : Type*} {W : Set (ι → ℕ)} {B : ℕ}
    (hW : ∀ x ∈ W, ∀ i, x i ≤ B)
    {S : Finset (ι × ℕ)} (hS : StrictShatters W S) :
    ∀ t ∈ S, 1 ≤ t.2 ∧ t.2 < B := by
  intro t ht
  obtain ⟨x,hx,hx'⟩ := hS (fun _ => false)
  obtain ⟨y,hy,hy'⟩ := hS (fun _ => true)
  have hl : x t.1 < t.2 := hx' t ht
  have hu : t.2 < y t.1 := hy' t ht
  exact ⟨by omega, hu.trans_le (hW y hy t.1)⟩

theorem strictDimension_of_admissible {ι : Type*} {W : Set (ι → ℕ)} {B d : ℕ}
    (hW : ∀ x ∈ W, ∀ i, x i ≤ B)
    (hd : ∀ S : Finset (ι × ℕ), (∀ t ∈ S, 1 ≤ t.2 ∧ t.2 < B) →
      StrictShatters W S → S.card ≤ d) :
    ∀ S : Finset (ι × ℕ), StrictShatters W S → S.card ≤ d := fun S hs =>
  hd S (strictShatter_admissible hW hs) hs

#print axioms strictDimension_of_admissible
end CriticalEntropy

-- Source module MeanGap

open scoped BigOperators
namespace CriticalEntropy
variable {R A : Type*} [Fintype R] [Fintype A]

theorem FiniteLaw.E_sum {U : Type*} [Fintype U] (P : FiniteLaw R) (f : R → U → ℝ) :
    P.E (fun x => ∑ u, f x u) = ∑ u, P.E (fun x => f x u) := by
  unfold FiniteLaw.E
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

noncomputable def coordinateMean (P : FiniteLaw R) (x : R → A → ℤ) (i : A) : ℝ :=
  P.E (fun r => (x r i:ℝ))

noncomputable def gapEnergy (P : FiniteLaw R) (x : R → A → ℤ) (k : A → ℤ) : ℝ :=
  (∑ i, P.E (fun r => gap (k i) (x r i)))/(Fintype.card A:ℝ)

noncomputable def farEnergy (P : FiniteLaw R) (x : R → A → ℤ) : ℝ :=
  (∑ i, P.E₂ (fun r s => farPair (x r i) (x s i)))/(Fintype.card A:ℝ)

theorem mean_gap_bound (P : FiniteLaw R) (x : R → A → ℤ)
    (k : A → ℤ) (u : A → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hlo : ∀ i, (k i:ℝ) ≤ u i) (hhi : ∀ i, u i ≤ (k i:ℝ)+1) :
    gapEnergy P x k ≤ lam*(nL2 (fun i => u i-((k i:ℝ)+1/2)))^2 +
      (25+128/lam)*(farEnergy P x+(nL2 (fun i => coordinateMean P x i-u i))^2) := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset A)) =>
    one_dimensional_finite_gap P (fun r => x r i) (k i) (u i) lam hlam (hlo i) (hhi i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib] at h
  have hh := div_le_div_of_nonneg_right h (show 0 ≤ (Fintype.card A:ℝ) by positivity)
  unfold gapEnergy farEnergy coordinateMean
  simp_rw [nL2_sq]
  simpa only [add_div,mul_div_assoc] using hh

theorem gapEnergy_posterior_average {O : Type*} [Fintype O]
    (P : FiniteLaw R) (K : R → FiniteLaw O) (x : R → A → ℤ) (k : A → ℤ) :
    (P.observe K).E (fun o => gapEnergy (P.posterior K o) x k) = gapEnergy P x k := by
  unfold gapEnergy
  simp_rw [div_eq_mul_inv, mul_comm _ ((Fintype.card A:ℝ)⁻¹), FiniteLaw.E_smul,
    FiniteLaw.E_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact P.posterior_expectation_marginal K (fun r => gap (k i) (x r i))

#print axioms mean_gap_bound
#print axioms gapEnergy_posterior_average
end CriticalEntropy

-- Source module GapAverage

open scoped BigOperators
namespace CriticalEntropy
variable {R A O : Type*} [Fintype R] [Fintype A] [Fintype O]

private theorem closeHalfBudget (G A HT HS ξ : ℝ)
    (h : G ≤ (1/16:ℝ)*A+(G/2+HT+7*HS)) (hs : 14*HS ≤ ξ) :
    G ≤ (1/8:ℝ)*A+2*HT+ξ := by linarith

theorem aggregated_gap_from_shell_budgets
    (P : FiniteLaw R) (K : R → FiniteLaw O)
    (x : R → A → ℤ) (k : A → ℤ) (u : A → ℝ)
    (hlo : ∀ i, (k i:ℝ) ≤ u i) (hhi : ∀ i, u i ≤ (k i:ℝ)+1)
    (θ s ξ T : ℝ)
    (htheta : 24*(25+128/(1/16:ℝ))*θ ≤ 1/2)
    (hs : 14*(25+128/(1/16:ℝ))*s ≤ ξ)
    (hJ : (P.observe K).E (fun o => farEnergy (P.posterior K o) x) ≤
      24*θ*gapEnergy P x k+6*s)
    (hD : (P.observe K).E (fun o =>
      (nL2 (fun i => coordinateMean (P.posterior K o) x i-u i))^2) ≤ T+s) :
    gapEnergy P x k ≤ (1/8)*(nL2 (fun i => u i-((k i:ℝ)+1/2)))^2 +
      2*(25+128/(1/16:ℝ))*T+ξ := by
  let lam : ℝ := 1/16
  let H : ℝ := 25+128/lam
  let A := (nL2 (fun i => u i-((k i:ℝ)+1/2)))^2
  let L := P.observe K
  let G := gapEnergy P x k
  have hlam : 0 < lam := by norm_num [lam]
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hG : 0 ≤ G := by
    unfold G gapEnergy
    exact div_nonneg (Finset.sum_nonneg (fun i _ => P.E_nonneg (fun r => gap_nonneg _ _))) (by positivity)
  have h := L.E_mono (fun o => mean_gap_bound (P.posterior K o) x k u lam hlam hlo hhi)
  change L.E (fun o => gapEnergy (P.posterior K o) x k) ≤
    L.E (fun o => lam*A + H*(farEnergy (P.posterior K o) x+
      (nL2 (fun i => coordinateMean (P.posterior K o) x i-u i))^2)) at h
  rw [gapEnergy_posterior_average,L.E_add,L.E_const,L.E_smul,L.E_add] at h
  have hh := add_le_add hJ hD
  have hmul := mul_le_mul_of_nonneg_left hh hH
  have habs : H*(24*θ)*G ≤ G/2 := by
    have h0 : H*(24*θ) ≤ 1/2 := by
      change 24*(25+128/(1/16:ℝ))*θ ≤ 1/2 at htheta
      dsimp [H,lam]
      nlinarith only [htheta]
    nlinarith only [mul_le_mul_of_nonneg_right h0 hG]
  change G ≤ (1/8)*A+2*H*T+ξ
  change 14*H*s ≤ ξ at hs
  change G ≤ lam*A + _ at h
  change H*((L.E fun o => farEnergy (P.posterior K o) x)+
    (L.E fun o => (nL2 fun i => coordinateMean (P.posterior K o) x i-u i)^2)) ≤
    H*(24*θ*G+6*s+(T+s)) at hmul
  have hfinal := h.trans (add_le_add_left hmul (lam*A))
  have hre : H*(24*θ*G+6*s+(T+s)) = H*(24*θ)*G+H*T+7*(H*s) := by ring
  rw [hre] at hfinal
  have hs' : 14*(H*s) ≤ ξ := by linarith only [hs]
  change G ≤ (1/16:ℝ)*A + (H*(24*θ)*G+H*T+7*(H*s)) at hfinal
  have hhalf : G ≤ (1/16:ℝ)*A + (G/2+H*T+7*(H*s)) :=
    hfinal.trans (add_le_add_left (add_le_add_right (add_le_add_right habs _) _) _)
  have hEnd := closeHalfBudget G A (H*T) (H*s) ξ hhalf hs'
  convert hEnd using 1 <;> ring

#print axioms aggregated_gap_from_shell_budgets
end CriticalEntropy

-- Source module ShellPartition

namespace CriticalEntropy

theorem dyadic_eventually (g s : ℝ) (hs : 0 < s) :
    ∃ j : ℕ, g ≤ (2:ℝ)^j*s := by
  obtain ⟨j,hj⟩ := exists_nat_gt (g/s)
  refine ⟨j,?_⟩
  have hp : (j:ℝ) ≤ (2:ℝ)^j := by exact_mod_cast (show j < 2^j from Nat.lt_two_pow_self).le
  exact ((div_lt_iff₀ hs).mp hj).le.trans (mul_le_mul_of_nonneg_right hp hs.le)

noncomputable def dyadicShell (g s : ℝ) (hs : 0 < s) : ℕ :=
  Nat.find (dyadic_eventually g s hs)

theorem dyadicShell_upper (g s : ℝ) (hs : 0 < s) :
    g ≤ (2:ℝ)^(dyadicShell g s hs)*s := Nat.find_spec (dyadic_eventually g s hs)

theorem dyadicShell_zero_iff {g s : ℝ} (hs : 0 < s) :
    dyadicShell g s hs = 0 ↔ g ≤ s := by
  constructor
  · intro hh
    simpa [hh] using dyadicShell_upper g s hs
  · intro hh
    apply Nat.le_zero.mp
    exact Nat.find_min' (dyadic_eventually g s hs) (m:=0) (by simpa using hh)

theorem dyadicShell_succ_bounds {g s : ℝ} (hs : 0 < s) {j : ℕ}
    (hj : dyadicShell g s hs = j+1) :
    (2:ℝ)^j*s < g ∧ g ≤ 2*((2:ℝ)^j*s) := by
  have hup := dyadicShell_upper g s hs
  rw [hj,pow_succ] at hup
  have hlt : j < Nat.find (dyadic_eventually g s hs) := by
    change j < dyadicShell g s hs
    rw [hj]
    exact Nat.lt_succ_self j
  have hn := Nat.find_min (dyadic_eventually g s hs) hlt
  constructor
  · exact lt_of_not_ge hn
  · linarith

theorem dyadicShell_polynomial_bound {g B s : ℝ} (hs : 0 < s)
    (hB : 0 ≤ B) (hg : g ≤ B^2) :
    dyadicShell g s hs ≤ ⌈B^2/s⌉₊ := by
  apply Nat.find_min' (dyadic_eventually g s hs)
  have hj : B^2/s ≤ ((⌈B^2/s⌉₊:ℕ):ℝ) := Nat.le_ceil _
  have hp : (((⌈B^2/s⌉₊:ℕ):ℝ)) ≤ (2:ℝ)^(⌈B^2/s⌉₊:ℕ) := by
    exact_mod_cast (show (⌈B^2/s⌉₊:ℕ) < 2^(⌈B^2/s⌉₊:ℕ) from Nat.lt_two_pow_self).le
  exact hg.trans ((div_le_iff₀ hs).mp (hj.trans hp))

#print axioms dyadicShell_succ_bounds
#print axioms dyadicShell_polynomial_bound
end CriticalEntropy

-- Source module ObservationSchedule

open scoped BigOperators
namespace CriticalEntropy.FiniteLaw
attribute [local instance] Classical.propDecidable

variable {U V I T : Type*} [Fintype U] [Fintype V] [Fintype I] [Fintype T]

theorem push_weight {U V : Type*} [Fintype U] [Fintype V] (P : FiniteLaw U)
    (f : U → V) (v : V) :
    (P.push f).w v = ∑ u, if f u = v then P.w u else 0 := by
  classical
  unfold push observe marginal E point
  simp only [mul_ite,mul_one,mul_zero]
  apply Finset.sum_congr rfl
  intro u _
  rw [eq_comm (a:=v)]

theorem push_weight_of_injective (P : FiniteLaw U) (f : U → V)
    (hf : Function.Injective f) (u : U) : (P.push f).w (f u) = P.w u := by
  classical
  rw [push_weight]
  simp [hf.eq_iff]

theorem push_weight_zero_of_not_range (P : FiniteLaw U) (f : U → V)
    (v : V) (hv : v ∉ Set.range f) : (P.push f).w v = 0 := by
  classical
  rw [push_weight]
  have hh : ∀ x, f x ≠ v := fun x h => hv ⟨x,h⟩
  simp [hh]

noncomputable def sigmaLaw {I : Type*} [Fintype I] {β : I → Type*} [∀ i,Fintype (β i)]
    (P : FiniteLaw I) (K : ∀ i, FiniteLaw (β i)) : FiniteLaw (Σ i, β i) where
  w := fun r => P.w r.1 * (K r.1).w r.2
  w_nonneg := fun r => mul_nonneg (P.w_nonneg _) ((K r.1).w_nonneg _)
  w_sum := by
    classical
    rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum,fun i => (K i).w_sum,mul_one]
    exact P.w_sum

noncomputable def recordKernel {I : Type*} [Fintype I] (shell : U → I) (j : I → ℕ)
    (K : U → FiniteLaw T) (u : U) : FiniteLaw (Σ i : I, Fin (j i) → T) := by
  classical
  exact (pi (κ:=Fin (j (shell u))) (fun _ => K u)).push (fun w => ⟨shell u,w⟩)

theorem recordKernel_weight_own (shell : U → I) (j : I → ℕ) (K : U → FiniteLaw T)
    (u : U) (w : Fin (j (shell u)) → T) :
    (recordKernel shell j K u).w ⟨shell u,w⟩ = ∏ i, (K u).w (w i) := by
  classical
  unfold recordKernel
  have hi : Function.Injective (fun w : Fin (j (shell u)) → T =>
      (⟨shell u,w⟩ : Σ i : I, Fin (j i) → T)) := by
    intro a b h
    cases h
    rfl
  rw [push_weight_of_injective _ _ hi] <;> rfl

theorem recordKernel_support_shell (shell : U → I) (j : I → ℕ) (K : U → FiniteLaw T)
    (u : U) (w : Σ i : I, Fin (j i) → T) (h : 0 < (recordKernel shell j K u).w w) :
    w.1 = shell u := by
  by_contra! hh
  have hnr : w ∉ Set.range (fun w : Fin (j (shell u)) → T => (⟨shell u,w⟩ : Σ i : I, Fin (j i) → T)) := by
    rintro ⟨_, he⟩
    exact hh (congrArg Sigma.fst he).symm
  unfold recordKernel at h
  rw [push_weight_zero_of_not_range _ _ _ hnr] at h
  exact (lt_irrefl _ h)

#print axioms recordKernel_weight_own
#print axioms recordKernel_support_shell

theorem word_weight_domination {I : Type*} [Fintype I] [DecidableEq I]
    (P Q : FiniteLaw T) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t, P.w t ≤ M*Q.w t) (w : I → T) :
    (pi (fun _ : I => P)).w w ≤ M^Fintype.card I*(pi (fun _ : I => Q)).w w := by
  change (∏ i, P.w (w i)) ≤ M^Fintype.card I*(∏ i, Q.w (w i))
  have hm : M^Fintype.card I = ∏ _ : I, M := by simp
  rw [hm, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun i _ => P.w_nonneg _) (fun i _ => h _)

#print axioms word_weight_domination
end CriticalEntropy.FiniteLaw

-- Source module GapUniformBound

open scoped BigOperators
namespace CriticalEntropy

theorem gap_bounded_integer {B : ℕ} (hB : 0 < B)
    {k : ℤ} (hk₀ : 0 ≤ k) (hk₁ : k < (B:ℤ))
    {y : ℤ} (hy₀ : 0 ≤ y) (hy₁ : y ≤ (B:ℤ)) :
    gap k y ≤ (B:ℝ)*((B:ℝ)-1) := by
  have hL : 1-(B:ℤ) ≤ y-k := by omega
  have hU : y-k ≤ (B:ℤ) := by omega
  have hL' : 1-(B:ℝ) ≤ (y:ℝ)-k := by exact_mod_cast hL
  have hU' : (y:ℝ)-k ≤ (B:ℝ) := by exact_mod_cast hU
  have hp : 0 ≤ ((B:ℝ)-((y:ℝ)-k))*((y:ℝ)-k+(B:ℝ)-1) :=
    mul_nonneg (sub_nonneg.mpr hU') (by linarith)
  unfold gap
  nlinarith only [hp]

theorem point_gap_average_bounded {A : Type*} [Fintype A] (hA : 0 < Fintype.card A)
    {B : ℕ} (hB : 0 < B) {k y : A → ℤ}
    (h₀ : ∀ i, 0 ≤ k i) (h₁ : ∀ i, k i < (B:ℤ))
    (h₂ : ∀ i, 0 ≤ y i) (h₃ : ∀ i, y i ≤ (B:ℤ)) :
    (∑ i, gap (k i) (y i))/(Fintype.card A:ℝ) < (B:ℝ)^2 := by
  have hsum : ∑ i, gap (k i) (y i) ≤ ∑ _ : A, (B:ℝ)*((B:ℝ)-1) :=
    Finset.sum_le_sum (fun i _ => gap_bounded_integer hB (h₀ i) (h₁ i) (h₂ i) (h₃ i))
  have hc : 0 < (Fintype.card A:ℝ) := by exact_mod_cast hA
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  have hh : (∑ i, gap (k i) (y i))/(Fintype.card A:ℝ) ≤ (B:ℝ)*((B:ℝ)-1) :=
    (div_le_iff₀ hc).mpr (by simpa only [mul_comm (Fintype.card A:ℝ)] using hsum)
  exact hh.trans_lt (by nlinarith)

#print axioms point_gap_average_bounded
end CriticalEntropy

-- Source module RecordDomination

open scoped BigOperators
namespace CriticalEntropy.FiniteLaw

variable {R T I : Type*} [Fintype R] [Fintype T] [Fintype I]

noncomputable def recordReference (hI : 0 < Fintype.card I)
    (j : I → ℕ) (ref : FiniteLaw T) : FiniteLaw (Σ i : I, Fin (j i) → T) :=
  sigmaLaw (uniform hI) (fun i => pi (κ := Fin (j i)) (fun _ => ref))

theorem record_domination_bound (hI : 0 < Fintype.card I) (shell : R → I)
    (j : I → ℕ) (K : R → FiniteLaw T) (ref : FiniteLaw T) {M : ℝ} (hM : 1 ≤ M)
    (L : ℕ) (hj : ∀ i, j i ≤ L) (hk : ∀ r t, (K r).w t ≤ M*ref.w t)
    (r : R) (w : Σ i : I, Fin (j i) → T) :
    (recordKernel shell j K r).w w ≤
      ((Fintype.card I:ℝ)*M^L)*(recordReference hI j ref).w w := by
  classical
  obtain ⟨c,w⟩ := w
  by_cases he : c = shell r
  · subst c
    rw [recordKernel_weight_own]
    have hq := word_weight_domination (K r) ref (show 0 ≤ M by linarith)
      (hk r) w
    simp only [Fintype.card_fin] at hq
    refine hq.trans ?_
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (hj (shell r)))
      ((pi (fun _ : Fin (j (shell r)) => ref)).w_nonneg w)
    have hI' : (Fintype.card I:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hI)
    unfold recordReference sigmaLaw uniform
    change M^(j (shell r))*(pi (fun _ : Fin (j (shell r)) => ref)).w w ≤
      ((Fintype.card I:ℝ)*M^L)*((Fintype.card I:ℝ)⁻¹*(pi (fun _ : Fin (j (shell r)) => ref)).w w)
    convert hh using 1 <;> field_simp <;> ring
  · have hzero : (recordKernel shell j K r).w ⟨c,w⟩ = 0 := by
      apply le_antisymm _ ((recordKernel shell j K r).w_nonneg _)
      by_contra! hp
      exact he (recordKernel_support_shell shell j K r ⟨c,w⟩ hp)
    rw [hzero]
    exact mul_nonneg (by positivity) ((recordReference hI j ref).w_nonneg _)

#print axioms record_domination_bound
end CriticalEntropy.FiniteLaw

-- Source module MixtureLaw

open scoped BigOperators
namespace CriticalEntropy.FiniteLaw

variable {T : Type*} [Fintype T]

noncomputable def mixHalf (P Q : FiniteLaw T) : FiniteLaw T where
  w := fun t => P.w t/2+Q.w t/2
  w_nonneg := fun t => add_nonneg (div_nonneg (P.w_nonneg t) (by norm_num))
    (div_nonneg (Q.w_nonneg t) (by norm_num))
  w_sum := by
    rw [Finset.sum_add_distrib]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul,P.w_sum,Q.w_sum]
    norm_num

noncomputable def refWithAtom (hT : 0 < Fintype.card T) (a : T) : FiniteLaw T :=
  mixHalf (point a) (uniform hT)

theorem refWithAtom_atom (hT : 0 < Fintype.card T) (a : T) :
    1/2 ≤ (refWithAtom hT a).w a := by
  classical
  change (1:ℝ)/2 ≤ (point a).w a/2+((Fintype.card T:ℝ))⁻¹/2
  have h : (point a).w a = 1 := by simp [point]
  rw [h]
  have hnon : 0 ≤ ((Fintype.card T:ℝ))⁻¹/2 := by positivity
  linarith

theorem refWithAtom_all (hT : 0 < Fintype.card T) (a t : T) :
    ((Fintype.card T:ℝ))⁻¹/2 ≤ (refWithAtom hT a).w t := by
  classical
  change _ ≤ (point a).w t/2+((Fintype.card T:ℝ))⁻¹/2
  exact le_add_of_nonneg_left (div_nonneg ((point a).w_nonneg t) (by norm_num))

theorem all_weights_le_one (P : FiniteLaw T) (t : T) : P.w t ≤ 1 := by
  rw [← P.w_sum]
  exact Finset.single_le_sum (fun s _ => P.w_nonneg s) (Finset.mem_univ t)

#print axioms refWithAtom_atom
#print axioms refWithAtom_all
end CriticalEntropy.FiniteLaw

-- Source module GapWeights

open scoped BigOperators
namespace CriticalEntropy

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem choose_test_real_input (B : ℕ) (x : A → ℕ) (i a : A)
    (u b : Bool) (t : ℕ) (h : chooseGapTest B x i u = (some (a,t), b)) :
    (i,u) = (a,b) := by
  cases u with
  | false =>
    by_cases hh : x i+1 < B
    · simp [chooseGapTest,hh] at h
      simp [h.1.1,h.2]
    · simp [chooseGapTest,hh] at h
  | true =>
    by_cases hh : 1 ≤ x i-1 ∧ x i-1 < B
    · simp [chooseGapTest,hh] at h
      simp [h.1.1,h.2]
    · simp [chooseGapTest,hh] at h

theorem encoded_choose_real_input (B : ℕ) (x : A → ℕ)
    (p : A × Bool) (a : A) (b : Bool) (t : Fin (B+1))
    (h : encodeGapTest B (chooseGapTest B x p.1 p.2) = (some (a,t),b)) :
    p = (a,b) := by
  have h₁ := congrArg (fun v => decodeGapTest v.1) h
  change decodeGapTest (encodeGapTest B (chooseGapTest B x p.1 p.2)).1 =
    decodeGapTest (some (a,t)) at h₁
  rw [chooseGapTest_encode_decode] at h₁
  change (chooseGapTest B x p.1 p.2).1 = some (a,t.val) at h₁
  have h₂ := congrArg Prod.snd h
  simp only [encodeGapTest_snd] at h₂
  have he : chooseGapTest B x p.1 p.2 = (some (a,t.val),b) := Prod.ext h₁ h₂
  exact choose_test_real_input B x p.1 a p.2 b t.val he

theorem gapKernel_real_weight_le (B : ℕ) (k : A → ℤ) (x : A → ℕ)
    (hs : 0 < ∑ i, gap (k i) (x i:ℤ)) (i : A) (t : Fin (B+1)) (b : Bool) :
    (gapKernel B k x hs).w (some (i,t),b) ≤
      gap (k i) (x i:ℤ)/(2*(∑ j, gap (k j) (x j:ℤ))) := by
  classical
  let f := fun p : A × Bool => encodeGapTest B (chooseGapTest B x p.1 p.2)
  let Q := (gapCoord k (fun i => (x i:ℤ)) hs).product fairBool
  change (Q.push f).w _ ≤ _
  rw [FiniteLaw.push_weight]
  calc
    _ ≤ ∑ p : A × Bool, if p = (i,b) then Q.w p else 0 := by
      apply Finset.sum_le_sum
      intro p _
      by_cases hp : f p = (some (i,t),b)
      · have h := encoded_choose_real_input B x p i b t hp
        simp only [if_pos hp,if_pos h,le_refl]
      · rw [if_neg hp]
        split
        · exact Q.w_nonneg _
        · exact le_rfl
    _ = _ := by
      simp [Q, FiniteLaw.product, gapCoord, fairBool]
      ring

#print axioms gapKernel_real_weight_le

theorem gap_test_alphabet_bound {B : ℕ} (hB : 2 ≤ B) (hm : 0 < Fintype.card A) :
    (Fintype.card (Option (A × Fin (B+1)) × Bool) : ℝ) ≤
      4*(Fintype.card A:ℝ)*(B:ℝ) := by
  rw [Fintype.card_prod,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  push_cast
  have hB' : (2:ℝ) ≤ B := by exact_mod_cast hB
  have hm' : (1:ℝ) ≤ Fintype.card A := by exact_mod_cast hm
  nlinarith only [hm',mul_nonneg (sub_nonneg.mpr hB') (show 0 ≤ (Fintype.card A:ℝ) by positivity)]

theorem normal_gap_record_weight_bound {m B C s : ℝ} (hm : 0 < m) (hB : 0 < B)
    (hC : 0 < C) (hs : 0 < s) (hcard : C ≤ 4*m*B) :
    B^2/(2*m*s) ≤ (4*B^3/s)*(C⁻¹/2) := by
  have he : (4*B^3/s)*(C⁻¹/2) = 4*B^3/(2*C*s) := by field_simp; ring
  rw [he]
  apply (div_le_div_iff₀ (by positivity : 0 < 2*m*s) (by positivity : 0 < 2*C*s)).mpr
  have hp : 0 ≤ (4*m*B-C)*(2*B^2*s) :=
    mul_nonneg (sub_nonneg.mpr hcard) (by positivity)
  nlinarith only [hp]

#print axioms gap_test_alphabet_bound
end CriticalEntropy

-- Source module ShellParameters

namespace CriticalEntropy

theorem shell_density_budget (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) (C : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (B ξ : ℝ), 2 ≤ B → 0 < ξ → ξ < 1 →
      ∀ d : ℕ, 0 < d →
      let s := δ*ξ
      (B^2/s)*((⌈B^2/s⌉₊+1:ℕ):ℝ)*(4*B^3/s)^(C*d) ≤
        Real.exp (A*(d:ℝ)*Real.log (Real.exp 1*B/ξ)) := by
  let k₁ := 1/δ
  let k₂ := 1/δ+2
  let k₃ := 4/δ
  let A := Real.log k₁+Real.log k₂+4+(C:ℝ)*(Real.log k₃+3)
  have hk₁ : 1 ≤ k₁ := (le_div_iff₀ hδ).mpr (by simpa using hδ')
  have hk₂ : 1 ≤ k₂ := by dsimp [k₂,k₁] at *; linarith
  have hk₃ : 1 ≤ k₃ := (le_div_iff₀ hδ).mpr (by linarith)
  have hk₁' : 0 < k₁ := by linarith
  have hk₂' : 0 < k₂ := by linarith
  have hk₃' : 0 < k₃ := by linarith
  have hA : 0 < A := by
    dsimp [A]
    have h₁ := Real.log_nonneg hk₁
    have h₂ := Real.log_nonneg hk₂
    have h₃ := Real.log_nonneg hk₃
    positivity
  refine ⟨A,hA,fun B ξ hB hξ hξ' d hd => ?_⟩
  dsimp only
  let z := B/ξ
  have hB' : 0 < B := by linarith
  have hz : 0 < z := div_pos hB' hξ
  have hz' : 1 ≤ z := (le_div_iff₀ hξ).mpr (by linarith)
  have hℓ := Real.log_nonneg hz'
  have hξ₂ : ξ^2 ≤ ξ := by nlinarith [mul_nonneg hξ.le (sub_nonneg.mpr hξ'.le)]
  have hξ₃ : ξ^3 ≤ ξ := by nlinarith [mul_nonneg hξ.le (sub_nonneg.mpr hξ₂),hξ₂]
  have h₁ : B^2/(δ*ξ) ≤ k₁*z^2 := by
    have he : k₁*z^2 = B^2/(δ*ξ^2) := by dsimp [k₁,z]; field_simp <;> ring
    rw [he]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hξ₂ hδ.le)
  have h₂ : ((⌈B^2/(δ*ξ)⌉₊+1:ℕ):ℝ) ≤ k₂*z^2 := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ B^2/(δ*ξ) by positivity)
    have hz₂ : 1 ≤ z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz') (show 0 ≤ z+1 by positivity)]
    push_cast
    have he : k₂*z^2 = k₁*z^2+2*z^2 := by dsimp [k₁,k₂]; ring
    rw [he]
    linarith
  have h₃ : 4*B^3/(δ*ξ) ≤ k₃*z^3 := by
    have he : k₃*z^3 = 4*B^3/(δ*ξ^3) := by dsimp [k₃,z]; field_simp <;> ring
    rw [he]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hξ₃ hδ.le)
  have hp : (B^2/(δ*ξ))*((⌈B^2/(δ*ξ)⌉₊+1:ℕ):ℝ)*(4*B^3/(δ*ξ))^(C*d) ≤
      (k₁*z^2)*(k₂*z^2)*(k₃*z^3)^(C*d) :=
    mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity))
      (pow_le_pow_left₀ (by positivity) h₃ _) (by positivity) (by positivity)
  refine hp.trans ?_
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_exp, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow,Nat.cast_mul]
  have he : Real.exp 1*B/ξ = Real.exp 1*z := by dsimp [z]; ring
  rw [he,Real.log_mul (Real.exp_pos 1).ne' hz.ne',Real.log_exp]
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h0 : 0 ≤ Real.log k₁+Real.log k₂+4 :=
    by linarith [Real.log_nonneg hk₁,Real.log_nonneg hk₂]
  have h1 := mul_nonneg h0 (mul_nonneg (sub_nonneg.mpr hd') (show 0 ≤ 1+Real.log z by linarith))
  have h2 := mul_nonneg (show 0 ≤ Real.log k₁+Real.log k₂ by linarith [Real.log_nonneg hk₁,Real.log_nonneg hk₂]) hℓ
  have h3 := mul_nonneg (mul_nonneg (show 0 ≤ (C:ℝ) by positivity) (show 0 ≤ (d:ℝ) by positivity))
    (by have := mul_nonneg (Real.log_nonneg hk₃) hℓ; linarith : 0 ≤ Real.log k₃*Real.log z+3)
  change 0 ≤ _ at h3
  dsimp [A]
  nlinarith only [h1,h2,h3]

#print axioms shell_density_budget
end CriticalEntropy

-- Source module LawFibers

open scoped BigOperators
namespace CriticalEntropy.FiniteLaw

variable {R I : Type*} [Fintype R] [Fintype I] [DecidableEq R] [DecidableEq I]

def fiberSet (f : R → I) (i : I) : Finset R :=
  Finset.univ.filter (fun r => f r=i)

noncomputable def fiberMass (P : FiniteLaw R) (f : R → I) (i : I) : ℝ :=
  P.mass (fiberSet f i)

noncomputable def fiberLaw (P : FiniteLaw R) (f : R → I) (i : I) : FiniteLaw R :=
  if h : 0 < P.fiberMass f i then P.onEvent (fiberSet f i) h else P

theorem fiberMass_nonneg (P : FiniteLaw R) (f : R → I) (i : I) : 0 ≤ P.fiberMass f i :=
  Finset.sum_nonneg (fun r _ => P.w_nonneg r)

theorem fiberLaw_support (P : FiniteLaw R) (f : R → I) (i : I) (hi : 0 < P.fiberMass f i)
    (r : R) (hr : 0 < (P.fiberLaw f i).w r) : f r=i := by
  have h := P.onEvent_support (fiberSet f i) hi r (by simpa [fiberLaw,hi] using hr)
  exact (Finset.mem_filter.mp h).2

theorem fiberLaw_scaled (P : FiniteLaw R) (f : R → I) (i : I) (r : R) :
    P.fiberMass f i * (P.fiberLaw f i).w r =
      if f r=i then P.w r else 0 := by
  classical
  by_cases hi : 0 < P.fiberMass f i
  · by_cases hr : f r=i
    · have he : r ∈ fiberSet f i := by simp [fiberSet,hr]
      simp only [fiberLaw, dif_pos hi,onEvent,if_pos he,if_pos hr]
      change P.fiberMass f i*(P.w r/P.fiberMass f i) = P.w r
      field_simp
    · have he : r ∉ fiberSet f i := by simp [fiberSet,hr]
      simp [fiberLaw,hi,hr,onEvent,he]
  · have hz : P.fiberMass f i = 0 := le_antisymm (le_of_not_gt hi) (P.fiberMass_nonneg f i)
    rw [hz,zero_mul]
    by_cases hr : f r=i
    · have he : r ∈ fiberSet f i := by simp [fiberSet,hr]
      have hh : P.w r ≤ P.fiberMass f i :=
        Finset.single_le_sum (fun u _ => P.w_nonneg u) he
      have hw : P.w r=0 := le_antisymm (hh.trans (le_of_eq hz)) (P.w_nonneg r)
      simp [hr,hw]
    · simp [hr]

theorem fiberLaw_total (P : FiniteLaw R) (f : R → I) (h : R → ℝ) :
    P.E h = ∑ i, P.fiberMass f i*(P.fiberLaw f i).E h := by
  classical
  unfold E
  simp_rw [Finset.mul_sum,← mul_assoc,P.fiberLaw_scaled]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  simp [ite_mul]

#print axioms fiberLaw_scaled
#print axioms fiberLaw_total
end CriticalEntropy.FiniteLaw

-- Source module ScheduledPosterior

open scoped BigOperators
namespace CriticalEntropy.FiniteLaw

variable {R I T : Type*} [Fintype R] [Fintype I] [Fintype T] [DecidableEq R] [DecidableEq I]

noncomputable def fixedLengthKernel (j : ℕ) (K : R → FiniteLaw T) (r : R) :
    FiniteLaw (Fin j → T) :=
  pi (fun _ => K r)

theorem record_weight_as_fiber (shell : R → I) (j : I → ℕ)
    (K : R → FiniteLaw T) (r : R) (i : I) (w : Fin (j i) → T) :
    (recordKernel shell j K r).w ⟨i,w⟩ =
      if shell r=i then (fixedLengthKernel (j i) K r).w w else 0 := by
  by_cases hi : shell r=i
  · subst i
    rw [if_pos rfl,recordKernel_weight_own]
    rfl
  · rw [if_neg hi]
    apply le_antisymm _ ((recordKernel shell j K r).w_nonneg _)
    by_contra! hp
    exact hi (recordKernel_support_shell shell j K r ⟨i,w⟩ hp).symm

theorem posterior_schedule_factor (P : FiniteLaw R) (shell : R → I) (j : I → ℕ)
    (K : R → FiniteLaw T) (i : I) (w : Fin (j i) → T) :
    P.marginal (recordKernel shell j K) ⟨i,w⟩ =
      P.fiberMass shell i * (P.fiberLaw shell i).marginal (fixedLengthKernel (j i) K) w := by
  unfold marginal E
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  dsimp only
  rw [record_weight_as_fiber, ← mul_assoc, P.fiberLaw_scaled]
  by_cases h : shell r=i <;> simp [h]

theorem scheduled_posterior_agrees (P : FiniteLaw R) (shell : R → I) (j : I → ℕ)
    (K : R → FiniteLaw T) (i : I) (w : Fin (j i) → T)
    (h : 0 < P.marginal (recordKernel shell j K) ⟨i,w⟩) :
    P.posterior (recordKernel shell j K) ⟨i,w⟩ =
      (P.fiberLaw shell i).posterior (fixedLengthKernel (j i) K) w := by
  have hfac := P.posterior_schedule_factor shell j K i w
  have hm : 0 < P.fiberMass shell i := by
    by_contra! hm
    have hz := le_antisymm hm (P.fiberMass_nonneg shell i)
    rw [hfac,hz,zero_mul] at h
    linarith
  have hq : 0 < (P.fiberLaw shell i).marginal (fixedLengthKernel (j i) K) w := by
    rw [hfac] at h
    exact pos_of_mul_pos_right h hm.le
  unfold posterior
  rw [dif_pos h, dif_pos hq]
  congr 1
  funext r
  rw [record_weight_as_fiber, hfac]
  by_cases hr : shell r=i
  · rw [if_pos hr]
    have hh := P.fiberLaw_scaled shell i r
    rw [if_pos hr] at hh
    rw [← hh]
    field_simp <;> ring
  · rw [if_neg hr, mul_zero, zero_div]
    have hh := P.fiberLaw_scaled shell i r
    rw [if_neg hr] at hh
    have hz := (mul_eq_zero.mp hh).resolve_left hm.ne'
    rw [hz,zero_mul,zero_div]

#print axioms posterior_schedule_factor
#print axioms scheduled_posterior_agrees

theorem scheduled_posterior_average (P : FiniteLaw R) (shell : R → I) (j : I → ℕ)
    (K : R → FiniteLaw T) (F : I → FiniteLaw R → ℝ) :
    (P.observe (recordKernel shell j K)).E
      (fun w => F w.1 (P.posterior (recordKernel shell j K) w)) =
    ∑ i, P.fiberMass shell i*((P.fiberLaw shell i).observe (fixedLengthKernel (j i) K)).E
      (fun w => F i ((P.fiberLaw shell i).posterior (fixedLengthKernel (j i) K) w)) := by
  unfold E
  rw [Fintype.sum_sigma]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro w _
  let m := P.marginal (recordKernel shell j K) ⟨i,w⟩
  change m*F i (P.posterior (recordKernel shell j K) ⟨i,w⟩) =
    P.fiberMass shell i*((P.fiberLaw shell i).marginal (fixedLengthKernel (j i) K) w*
      F i ((P.fiberLaw shell i).posterior (fixedLengthKernel (j i) K) w))
  rw [← mul_assoc, ← P.posterior_schedule_factor shell j K i w]
  by_cases h : 0 < m
  · rw [P.scheduled_posterior_agrees shell j K i w h]
  · have h0 : m=0 := le_antisymm (le_of_not_gt h) (P.marginal_nonneg _ _)
    change m*_ = m*_
    simp [h0]

#print axioms scheduled_posterior_average
end CriticalEntropy.FiniteLaw

-- Source module ScheduledBudget

open scoped BigOperators
namespace CriticalEntropy.FiniteLaw

variable {R I T : Type*} [Fintype R] [Fintype I] [Fintype T] [DecidableEq R] [DecidableEq I]

theorem scheduled_expectation_budget (P : FiniteLaw R) (shell : R → I)
    (j : I → ℕ) (K : R → FiniteLaw T) (F : FiniteLaw R → ℝ)
    (G : R → ℝ) (a b : ℝ)
    (h : ∀ i, 0 < P.fiberMass shell i →
      ((P.fiberLaw shell i).observe (fixedLengthKernel (j i) K)).E
        (fun w => F ((P.fiberLaw shell i).posterior (fixedLengthKernel (j i) K) w))
        ≤ a*(P.fiberLaw shell i).E G+b) :
    (P.observe (recordKernel shell j K)).E
      (fun w => F (P.posterior (recordKernel shell j K) w)) ≤ a*P.E G+b := by
  rw [P.scheduled_posterior_average shell j K (fun _ Q => F Q)]
  calc
    _ ≤ ∑ i, P.fiberMass shell i*(a*(P.fiberLaw shell i).E G+b) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : 0 < P.fiberMass shell i
      · exact mul_le_mul_of_nonneg_left (h i hi) hi.le
      · have hz := le_antisymm (le_of_not_gt hi) (P.fiberMass_nonneg shell i)
        simp [hz]
    _ = _ := by
      have hm : ∑ i, P.fiberMass shell i = 1 := by
        have hh := P.fiberLaw_total shell (fun _ => (1:ℝ))
        simpa only [E_const,mul_one] using hh.symm
      have hG := P.fiberLaw_total shell G
      have he (i : I) :
          P.fiberMass shell i*(a*(P.fiberLaw shell i).E G+b) =
            a*(P.fiberMass shell i*(P.fiberLaw shell i).E G)+P.fiberMass shell i*b := by ring
      simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,← hG,hm,one_mul]

#print axioms scheduled_expectation_budget
end CriticalEntropy.FiniteLaw

