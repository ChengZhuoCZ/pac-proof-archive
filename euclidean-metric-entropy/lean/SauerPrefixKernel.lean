import Kernel
import SauerPatterns
import PosteriorJoint
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.FieldSimp

-- Source module PatternFlip

open scoped BigOperators
namespace CriticalEntropy

def flipPattern {ι : Type*} [Fintype ι] [DecidableEq ι] (base keep : Finset ι) : Finset ι :=
  Finset.univ.filter (fun i => (i ∈ base ↔ i ∈ keep))

theorem flipPattern_injective {ι : Type*} [Fintype ι] [DecidableEq ι] (base : Finset ι) :
    Function.Injective (flipPattern base) := by
  intro a b h
  ext i
  have he : i ∈ flipPattern base a ↔ i ∈ flipPattern base b := by rw [h]
  by_cases hi : i ∈ base
  · simpa [flipPattern,hi] using he
  · have hn : i ∉ a ↔ i ∉ b := by simpa [flipPattern,hi] using he
    simpa using not_congr hn

theorem bounded_pattern_indicator_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset (Finset ι)) (base : Finset ι) :
    (∑ keep : Finset ι, if flipPattern base keep ∈ F then (1:ℝ) else 0) ≤ F.card := by
  rw [← Finset.sum_filter]
  let keepers := Finset.univ.filter (fun keep => flipPattern base keep ∈ F)
  have h₀ : (keepers.image (flipPattern base)) ⊆ F := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    exact (Finset.mem_filter.mp ha).2
  have h₁ := Finset.card_le_card h₀
  rw [Finset.card_image_of_injective _ (flipPattern_injective _)] at h₁
  simpa [keepers] using (show (keepers.card:ℝ) ≤ F.card by exact_mod_cast h₁)

theorem E_pattern_indicator_sum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (P : FiniteLaw ι) (F : ι → Finset (Finset κ)) (base : ι → Finset κ) :
    (∑ keep : Finset κ, P.E (fun w => if flipPattern (base w) keep ∈ F w then (1:ℝ) else 0)) ≤
      P.E (fun w => ((F w).card:ℝ)) := by
  unfold FiniteLaw.E
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (bounded_pattern_indicator_sum (F i) (base i)) (P.w_nonneg i)

#print axioms E_pattern_indicator_sum
end CriticalEntropy

-- Source module WordSplit

open scoped BigOperators
namespace CriticalEntropy.FiniteLaw

variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T]
  [DecidableEq I] [DecidableEq J]

theorem pi_E_sum_split (Q : FiniteLaw T) (f : (I ⊕ J → T) → ℝ) :
    (pi (κ := I ⊕ J) (fun _ => Q)).E f =
      (pi (κ := I) (fun _ => Q)).E (fun a =>
        (pi (κ := J) (fun _ => Q)).E (fun b => f (Sum.elim a b))) := by
  classical
  unfold E pi
  rw [show (∑ i : I → T, (∏ i_1, Q.w (i i_1)) *
      ∑ i_1 : J → T, (∏ i_2, Q.w (i_1 i_2)) * f (Sum.elim i i_1)) =
      ∑ p : (I → T) × (J → T), ((∏ i, Q.w (p.1 i)) *
        (∏ j, Q.w (p.2 j))) * f (Sum.elim p.1 p.2) by
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.mul_sum, mul_assoc]]
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow I J T) _ _ (fun z => ?_)
  let E := Equiv.sumArrowEquivProdArrow I J T
  have hz : Sum.elim (E z).1 (E z).2 = z := by
    funext i
    cases i <;> rfl
  change (∏ i : I ⊕ J, Q.w (z i)) * f z = _
  rw [Fintype.prod_sum_type, show Sum.elim
    ((Equiv.sumArrowEquivProdArrow I J T) z).1
    ((Equiv.sumArrowEquivProdArrow I J T) z).2 = z from hz] <;> rfl

#print axioms pi_E_sum_split

theorem pi_E_reindex (Q : FiniteLaw T) (e : I ≃ J) (f : (J → T) → ℝ) :
    (pi (κ := J) (fun _ => Q)).E f =
      (pi (κ := I) (fun _ => Q)).E (fun x => f (x ∘ e.symm)) := by
  classical
  unfold E pi
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl T)) _ _ (fun x => ?_)
  have hcomp : (Equiv.arrowCongr e.symm (Equiv.refl T) x) ∘ e.symm = x := by
    funext j
    simp [Equiv.arrowCongr,Function.comp_def]
  change (∏ j : J, Q.w (x j)) * f x =
    (∏ i : I, Q.w ((Equiv.arrowCongr e.symm (Equiv.refl T) x) i)) *
      f ((Equiv.arrowCongr e.symm (Equiv.refl T) x) ∘ e.symm)
  rw [hcomp]
  congr 1
  exact Fintype.prod_equiv e.symm _ _ (fun j => by simp [Equiv.arrowCongr])

#print axioms pi_E_reindex
end CriticalEntropy.FiniteLaw

-- Source module LawJensen

open scoped BigOperators
namespace CriticalEntropy.FiniteLaw

theorem pow_mean_le_mean_pow {ι : Type*} [Fintype ι] (P : FiniteLaw ι)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (k : ℕ) :
    (P.E a)^k ≤ P.E (fun i => (a i)^k) := by
  induction k with
  | zero =>
    simp only [pow_zero, P.E_const, le_refl]
  | succ k ih =>
    have hxy (i j : ι) : 0 ≤ (a i-a j)*((a i)^k-(a j)^k) := by
      obtain hij | hji := le_total (a i) (a j)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hij)
          (sub_nonpos.mpr (pow_le_pow_left₀ (ha i) hij _))
      · exact mul_nonneg (sub_nonneg.mpr hji)
          (sub_nonneg.mpr (pow_le_pow_left₀ (ha j) hji _))
    have h := P.E₂_nonneg hxy
    have hfun : (fun i j => (a i-a j)*((a i)^k-(a j)^k)) =
      (fun i j => (a i)^(k+1) - a i*(a j)^k - (a i)^k*a j + (a j)^(k+1)) := by
      funext i j
      simp only [pow_succ]
      ring
    rw [hfun] at h
    have hE₂sub (f g : ι → ι → ℝ) : P.E₂ (fun i j => f i j-g i j) = P.E₂ f-P.E₂ g := by
      unfold E₂
      simp_rw [P.E_sub]
    have hE₂add (f g : ι → ι → ℝ) : P.E₂ (fun i j => f i j+g i j) = P.E₂ f+P.E₂ g := by
      unfold E₂
      simp_rw [P.E_add]
    rw [hE₂add,hE₂sub,hE₂sub,P.E₂_mul,P.E₂_mul] at h
    have hLeft (f : ι → ℝ) : P.E₂ (fun i _ => f i) = P.E f := by
      unfold E₂
      simp_rw [P.E_const]
    have hRight (f : ι → ℝ) : P.E₂ (fun _ j => f j) = P.E f := P.E_const _
    rw [hLeft,hRight] at h
    have hm : P.E a * P.E (fun i => (a i)^k) ≤ P.E (fun i => (a i)^(k+1)) := by linarith
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right ih (P.E_nonneg ha)).trans (by simpa [mul_comm] using hm)

#print axioms pow_mean_le_mean_pow
end CriticalEntropy.FiniteLaw

-- Source module PrefixPosterior

open scoped BigOperators
namespace CriticalEntropy

variable {R T I : Type*} [Fintype R] [Fintype T] [Fintype I] [DecidableEq I]

/-- Conditional independent sampling of the tests given the latent row. -/
noncomputable def wordKernel (K : R → FiniteLaw T) (r : R) : FiniteLaw (I → T) :=
  FiniteLaw.pi (fun _ => K r)

theorem wordKernel_support (K : R → FiniteLaw T) {r : R} {w : I → T}
    (hw : 0 < (wordKernel K r).w w) (i : I) : 0 < (K r).w (w i) := by
  by_contra! hi
  have hz : (K r).w (w i) = 0 := le_antisymm hi ((K r).w_nonneg _)
  change 0 < ∏ j, (K r).w (w j) at hw
  have hp : (∏ j, (K r).w (w j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hz
  simp [hp] at hw

theorem posterior_prefix_realizes {S : Type*} (P : FiniteLaw R) (K : R → FiniteLaw T)
    (row : R → S → ℕ) (test : T → Option (S × ℕ)) (sign : T → Bool)
    (hK : ∀ r t, 0 < (K r).w t → realizes (row r) (test t) (sign t))
    (w : I → T) (r : R)
    (hw : 0 < P.marginal (wordKernel K) w)
    (hr : 0 < (P.posterior (wordKernel K) w).w r) :
    ∀ i, realizes (row r) (test (w i)) (sign (w i)) := by
  intro i
  exact hK r (w i) (wordKernel_support K (P.posterior_support (wordKernel K) w r hw hr) i)

#print axioms posterior_prefix_realizes

theorem all_events_iid (Q : FiniteLaw T) (accept : T → Bool) :
    (FiniteLaw.pi (κ := I) (fun _ => Q)).E
      (fun w => if ∀ i, accept (w i) = true then (1:ℝ) else 0) =
      (Q.E (fun t => if accept t then (1:ℝ) else 0))^Fintype.card I := by
  classical
  have he (w : I → T) :
      (if ∀ i, accept (w i) = true then (1:ℝ) else 0) =
        ∏ i, if accept (w i) then (1:ℝ) else 0 := by
    by_cases h : ∀ i, accept (w i) = true
    · simp [h]
    · push_neg at h
      obtain ⟨i,hi⟩ := h
      have hp : (∏ j, if accept (w j) then (1:ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [hp,if_neg]
      exact fun ha => hi (ha i)
  simp_rw [he]
  exact FiniteLaw.pi_E_iid_product (κ := I) Q (fun t : T => if accept t = true then (1:ℝ) else 0)

#print axioms all_events_iid
end CriticalEntropy

-- Source module PairJensen

open scoped BigOperators
namespace CriticalEntropy
variable {R T I : Type*} [Fintype R] [Fintype T] [Fintype I] [DecidableEq I]

theorem pair_pow_mean_le {R : Type*} [Fintype R] (Q : FiniteLaw R)
    (h : R → R → ℝ) (hn : ∀ x y, 0 ≤ h x y) (k : ℕ) :
    (Q.E₂ h)^k ≤ Q.E₂ (fun x y => (h x y)^k) := by
  unfold FiniteLaw.E₂
  exact (Q.pow_mean_le_mean_pow _ (fun x => Q.E_nonneg (hn x)) k).trans
    (Q.E_mono (fun x => Q.pow_mean_le_mean_pow (h x) (hn x) k))

theorem iid_tail_conflict_lower (Q : FiniteLaw R) (K : R → FiniteLaw T)
    (conflict : R → T → Bool) :
    (Q.E₂ (fun x y => (K x).E (fun t => if conflict y t then (1:ℝ) else 0)))^Fintype.card I ≤
    Q.E₂ (fun x y => (FiniteLaw.pi (κ := I) (fun _ => K x)).E
      (fun w => if ∀ i, conflict y (w i) = true then (1:ℝ) else 0)) := by
  classical
  simp_rw [all_events_iid]
  exact pair_pow_mean_le Q _ (fun x y => (K x).E_nonneg (fun t => by split <;> norm_num)) _

#print axioms iid_tail_conflict_lower
end CriticalEntropy

-- Source module PrefixConflictProb

open scoped BigOperators
namespace CriticalEntropy

variable {R T I J : Type*}
  [Fintype R] [Fintype T] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

noncomputable def oneStepConflict (P : FiniteLaw R) (K : R → FiniteLaw T)
    (conflict : R → T → Bool) (I : Type*) [Fintype I] [DecidableEq I] : ℝ :=
  let K₀ : R → FiniteLaw (I → T) := wordKernel K
  (P.observe K₀).E (fun w => (P.posterior K₀ w).E₂
    (fun x y => (K x).E (fun t => if conflict y t then 1 else 0)))

noncomputable def allStepConflict (P : FiniteLaw R) (K : R → FiniteLaw T)
    (conflict : R → T → Bool) (I J : Type*) [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] : ℝ :=
  let K₀ : R → FiniteLaw (I → T) := wordKernel K
  (P.observe K₀).E (fun w => (P.posterior K₀ w).E₂ (fun x y =>
    (FiniteLaw.pi (κ := J) (fun _ => K x)).E
      (fun z => if ∀ j, conflict y (z j) = true then 1 else 0)))

theorem oneStep_pow_le_allStep (P : FiniteLaw R) (K : R → FiniteLaw T)
    (conflict : R → T → Bool) :
    (oneStepConflict P K conflict I)^Fintype.card J ≤ allStepConflict P K conflict I J := by
  classical
  unfold oneStepConflict allStepConflict
  exact ((P.observe (wordKernel K)).pow_mean_le_mean_pow _
    (fun w => (P.posterior (wordKernel K) w).E₂_nonneg (fun x y =>
      (K x).E_nonneg (fun t => by split <;> norm_num))) _).trans
    ((P.observe (wordKernel K)).E_mono (fun w =>
      iid_tail_conflict_lower (I := J) (P.posterior (wordKernel K) w) K conflict))

#print axioms oneStep_pow_le_allStep
end CriticalEntropy

-- Source module PrefixEvent

open scoped BigOperators
namespace CriticalEntropy
variable {R T I J : Type*}
  [Fintype R] [Fintype T] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem FiniteLaw.E_mono_on_support {U : Type*} [Fintype U] (P : FiniteLaw U)
    {f g : U → ℝ} (h : ∀ u, 0 < P.w u → f u ≤ g u) :
    P.E f ≤ P.E g := by
  apply Finset.sum_le_sum
  intro u _
  by_cases hu : 0 < P.w u
  · exact mul_le_mul_of_nonneg_left (h u hu) hu.le
  · have hz : P.w u = 0 := le_antisymm (le_of_not_gt hu) (P.w_nonneg u)
    simp [hz]

/-- Upper-bound the posterior-replica conflict event by any corresponding event of the full word.
The implication hypothesis will identify that event as realization of the selected flipped pattern. -/
theorem allStep_le_word_event (P : FiniteLaw R) (K : R → FiniteLaw T)
    (conflict : R → T → Bool) (good : (I ⊕ J → T) → Prop) [DecidablePred good]
    (hgood : ∀ a y b, 0 < P.marginal (wordKernel (I := I) K) a →
      0 < (P.posterior (wordKernel (I := I) K) a).w y →
      (∀ j, conflict y (b j) = true) → good (Sum.elim a b)) :
    allStepConflict P K conflict I J ≤
      (P.observe (wordKernel K)).E (fun w => if good w then 1 else 0) := by
  classical
  let K₀ : R → FiniteLaw (I → T) := wordKernel K
  let K₁ : R → FiniteLaw (J → T) := wordKernel K
  let F (a : I → T) (x : R) := (K₁ x).E (fun b => if good (Sum.elim a b) then (1:ℝ) else 0)
  have h0 : allStepConflict P K conflict I J ≤
    (P.observe K₀).E (fun a => (P.posterior K₀ a).E (F a)) := by
    unfold allStepConflict
    apply (P.observe K₀).E_mono_on_support
    intro a ha
    apply (P.posterior K₀ a).E_mono
    intro x
    rw [← (P.posterior K₀ a).E_const (F a x)]
    apply (P.posterior K₀ a).E_mono_on_support
    intro y hy
    apply (K₁ x).E_mono
    intro b
    by_cases htail : ∀ j, conflict y (b j) = true
    · simp [htail, hgood a y b ha hy htail]
    · rw [if_neg htail]; split <;> norm_num
  have hEq : (P.observe K₀).E (fun a => (P.posterior K₀ a).E (F a)) =
      (P.observe (wordKernel K)).E (fun w => if good w then 1 else 0) := by
    rw [P.posterior_expectation_joint K₀ (fun x a => F a x)]
    have hObs : (P.observe (wordKernel K)).E (fun w => if good w then 1 else 0) =
      P.E (fun x => (wordKernel K x).E (fun w => if good w then 1 else 0)) := by
      simpa only [FiniteLaw.E_const] using P.posterior_expectation_joint
        (wordKernel K) (fun _ w => if good w then (1:ℝ) else 0)
    rw [hObs]
    apply congrArg P.E
    funext x
    exact (FiniteLaw.pi_E_sum_split (K x) (fun w => if good w then 1 else 0)).symm
  exact h0.trans_eq hEq

#print axioms allStep_le_word_event
end CriticalEntropy

-- Source module PrefixMask

open scoped BigOperators
namespace CriticalEntropy
variable {R T I J A : Type*} [Fintype R] [Fintype T] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

noncomputable def wordSigns (sign : T → Bool) (w : I ⊕ J → T) : Finset (I ⊕ J) :=
  Finset.univ.filter (fun i => sign (w i) = true)

def keepInl : Finset (I ⊕ J) :=
  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

noncomputable def oppConflict (row : R → A → ℕ) (test : T → Option (A × ℕ))
    (sign : T → Bool) (r : R) (t : T) : Bool := by
  classical
  exact if realizes (row r) (test t) (!sign t) then true else false

theorem oppConflict_spec (row : R → A → ℕ) (test : T → Option (A × ℕ))
    (sign : T → Bool) (r : R) (t : T) :
    oppConflict row test sign r t = true ↔ realizes (row r) (test t) (!sign t) := by
  classical
  simp [oppConflict]

end CriticalEntropy

-- Source module PrefixReindex

open scoped BigOperators
namespace CriticalEntropy
variable {R T I J : Type*} [Fintype R] [Fintype T] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

theorem kernel_reindex (K : R → FiniteLaw T) (e : I ≃ J) (x : R) (a : I → T) :
    (wordKernel K x).w a =
      (wordKernel K x).w (Equiv.arrowCongr e (Equiv.refl T) a) := by
  change (∏ i : I, (K x).w (a i)) =
    ∏ j : J, (K x).w ((Equiv.arrowCongr e (Equiv.refl T) a) j)
  exact Fintype.prod_equiv e _ _ (fun i => by simp [Equiv.arrowCongr])

theorem marginal_reindex (P : FiniteLaw R) (K : R → FiniteLaw T) (e : I ≃ J)
    (a : I → T) :
    P.marginal (wordKernel K) a =
      P.marginal (wordKernel K) (Equiv.arrowCongr e (Equiv.refl T) a) := by
  unfold FiniteLaw.marginal
  exact congrArg P.E (funext fun x => kernel_reindex K e x a)

theorem posterior_reindex (P : FiniteLaw R) (K : R → FiniteLaw T) (e : I ≃ J)
    (a : I → T) :
    P.posterior (wordKernel K) a =
      P.posterior (wordKernel K) (Equiv.arrowCongr e (Equiv.refl T) a) := by
  have hm := marginal_reindex P K e a
  unfold FiniteLaw.posterior
  by_cases h : 0 < P.marginal (wordKernel K) a
  · rw [dif_pos h, dif_pos (hm ▸ h)]
    congr 1
    funext x
    rw [kernel_reindex K e x a,hm]
  · rw [dif_neg h, dif_neg (hm ▸ h)]

theorem oneStepConflict_reindex (P : FiniteLaw R) (K : R → FiniteLaw T)
    (conflict : R → T → Bool) (e : I ≃ J) :
    oneStepConflict P K conflict I = oneStepConflict P K conflict J := by
  unfold oneStepConflict FiniteLaw.E
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl T)) _ _ (fun a => ?_)
  rw [show (P.observe (wordKernel K)).w a =
    (P.observe (wordKernel K)).w (Equiv.arrowCongr e (Equiv.refl T) a) from marginal_reindex P K e a]
  change _ * (P.posterior (wordKernel K) a).E₂ (fun x y =>
    (K x).E (fun t => if conflict y t then 1 else 0)) =
    _ * (P.posterior (wordKernel K) (Equiv.arrowCongr e (Equiv.refl T) a)).E₂ (fun x y =>
    (K x).E (fun t => if conflict y t then 1 else 0))
  rw [posterior_reindex P K e a]

#print axioms oneStepConflict_reindex
end CriticalEntropy

-- Source module PrefixAtSubset

open scoped BigOperators
namespace CriticalEntropy
variable {R T I J U A : Type*} [Fintype R] [Fintype T] [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U]

noncomputable def signsAt (sign : T → Bool) (w : U → T) : Finset U :=
  Finset.univ.filter (fun u => sign (w u) = true)

theorem prefix_mask_at_split (P : FiniteLaw R) (K : R → FiniteLaw T)
    (row : R → A → ℕ) (test : T → Option (A × ℕ)) (sign : T → Bool)
    (hK : ∀ r t, 0 < (K r).w t → realizes (row r) (test t) (sign t))
    (e : I ⊕ J ≃ U) (S : Finset U)
    (hI : ∀ i, e (Sum.inl i) ∈ S) (hJ : ∀ j, e (Sum.inr j) ∉ S) :
    let conflict := oppConflict row test sign
    (oneStepConflict P K conflict I)^Fintype.card J ≤
      (P.observe (wordKernel K)).E (fun w =>
        if flipPattern (signsAt sign w) S ∈
          patterns (Set.range row) (fun i => test (w i)) then 1 else 0) := by
  classical
  intro conflict
  let good (w : U → T) := flipPattern (signsAt sign w) S ∈
    patterns (Set.range row) (fun i => test (w i))
  have hRe : (P.observe (wordKernel K)).E
      (fun w : I ⊕ J → T => if good (w ∘ e.symm) then 1 else 0) =
      (P.observe (wordKernel K)).E (fun w : U → T => if good w then 1 else 0) := by
    have hobsL :
        (P.observe (wordKernel (I := I ⊕ J) K)).E
          (fun w => if good (w ∘ e.symm) then 1 else 0) =
        P.E (fun x => (wordKernel (I := I ⊕ J) K x).E
          (fun w => if good (w ∘ e.symm) then 1 else 0)) := by
      simpa only [FiniteLaw.E_const] using P.posterior_expectation_joint
        (wordKernel (I := I ⊕ J) K) (fun _ w => if good (w ∘ e.symm) then (1:ℝ) else 0)
    have hobsR :
        (P.observe (wordKernel (I := U) K)).E (fun w => if good w then 1 else 0) =
        P.E (fun x => (wordKernel (I := U) K x).E (fun w => if good w then 1 else 0)) := by
      simpa only [FiniteLaw.E_const] using P.posterior_expectation_joint
        (wordKernel (I := U) K) (fun _ w => if good w then (1:ℝ) else 0)
    rw [hobsL,hobsR]
    exact congrArg P.E (funext (fun x =>
      (FiniteLaw.pi_E_reindex (K x) e (fun w => if good w then 1 else 0)).symm))
  refine (oneStep_pow_le_allStep (J := J) P K conflict).trans
    ((allStep_le_word_event P K conflict (fun w : I ⊕ J → T => good (w ∘ e.symm)) ?_).trans_eq hRe)
  intro a r b ha hr hb
  simp only [good, patterns, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨row r,⟨r,rfl⟩,?_⟩
  intro u
  obtain ⟨v,rfl⟩ := e.surjective u
  cases v with
  | inl i =>
      have hh := posterior_prefix_realizes P K row test sign hK a r ha hr i
      cases hs : sign (a i) <;> simpa [flipPattern,signsAt,Function.comp_def,hI,hs] using hh
  | inr j =>
      have hh : realizes (row r) (test (b j)) (!sign (b j)) := (oppConflict_spec row test sign r (b j)).mp (hb j)
      cases hs : sign (b j) <;> simpa [flipPattern,signsAt,Function.comp_def,hJ,hs] using hh

#print axioms prefix_mask_at_split
end CriticalEntropy

-- Source module SauerGrowth

open scoped BigOperators
namespace CriticalEntropy

theorem choose_sum_exp_bound {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) :
    (∑ k ∈ Finset.Iic d, (n.choose k:ℝ)) ≤ (Real.exp 1 * (n:ℝ)/d)^d := by
  let t : ℝ := (d:ℝ)/n
  have hdp : (0:ℝ) < d := by exact_mod_cast hd
  have hnp : (0:ℝ) < n := by exact_mod_cast (hd.trans_le hdn)
  have ht : 0 < t := div_pos hdp hnp
  have ht1 : t ≤ 1 := (div_le_iff₀ hnp).mpr (by simpa using (show (d:ℝ) ≤ n by exact_mod_cast hdn))
  have h₁ : t^d*(∑ k ∈ Finset.Iic d, (n.choose k:ℝ)) ≤ (t+1)^n := by
    rw [Finset.mul_sum,add_pow]
    calc
      _ ≤ ∑ k ∈ Finset.Iic d, t^k*(n.choose k:ℝ) := by
        refine Finset.sum_le_sum (fun k hk => ?_)
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one ht.le ht1 (Finset.mem_Iic.mp hk)) (by positivity)
      _ ≤ _ := by
        simp only [one_pow,mul_one]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          rw [Finset.mem_range]
          exact Nat.lt_succ_of_le ((Finset.mem_Iic.mp hk).trans hdn)
        · intro _ _ _
          positivity
  have h₂ : (t+1)^n ≤ Real.exp (d:ℝ) := by
    rw [show (d:ℝ) = (n:ℝ)*t by dsimp [t]; field_simp, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  have h₃ : (∑ k ∈ Finset.Iic d, (n.choose k:ℝ)) ≤ Real.exp (d:ℝ) / t^d := by
    apply (le_div_iff₀ (pow_pos ht d)).mpr
    rw [mul_comm]
    exact h₁.trans h₂
  have hex : Real.exp (d:ℝ) = (Real.exp 1)^d := by simpa only [mul_one] using Real.exp_nat_mul 1 d
  rw [hex] at h₃
  have hbase : Real.exp 1/t=Real.exp 1*(n:ℝ)/d := by
    dsimp [t]
    field_simp
    <;> ring
  rw [← div_pow,hbase] at h₃
  exact h₃

theorem sauer_exponential_separation {θ : ℝ} (hθ : 0 < θ) :
    ∃ A : ℕ, 0 < A ∧ ∀ d : ℕ, 0 < d →
      (∑ j ∈ Finset.Iic d, ((A*d).choose j:ℝ)) < (1+θ)^(A*d) := by
  have hz : 0 < Real.log (1+θ) := Real.log_pos (by linarith)
  let z := Real.log (1+θ)
  obtain ⟨A,hA⟩ := exists_nat_gt (max 1 (2*Real.exp 1/z^2))
  have hA1 : (1:ℝ) < A := lt_of_le_of_lt (le_max_left _ _) hA
  have hAp : 0 < A := by
    have h : (0:ℝ) < A := by linarith
    exact_mod_cast h
  have hstrict : Real.exp 1*(A:ℝ) < (1+θ)^A := by
    have hA2 : 2*Real.exp 1/z^2 < (A:ℝ) := lt_of_le_of_lt (le_max_right _ _) hA
    have h := (div_lt_iff₀ (sq_pos_of_pos hz)).mp hA2
    have h₁ : Real.exp 1*(A:ℝ) < ((A:ℝ)*z)^2/2 := by
      have hp := mul_lt_mul_of_pos_left h (by linarith : (0:ℝ)<A)
      nlinarith [hp]
    have h₂ := Real.pow_div_factorial_le_exp (x := (A:ℝ)*z) (by positivity) 2
    norm_num at h₂
    rw [Real.exp_nat_mul,Real.exp_log (show 0 < 1+θ by linarith)] at h₂
    exact h₁.trans_le h₂
  refine ⟨A,hAp,fun d hd => ?_⟩
  have hdA : d ≤ A*d := by
    simpa using Nat.mul_le_mul_right d hAp
  have hb := choose_sum_exp_bound hd hdA
  have heq : Real.exp 1*((A*d:ℕ):ℝ)/d = Real.exp 1*(A:ℝ) := by
    have hdz : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
    push_cast
    field_simp
    <;> ring
  rw [heq] at hb
  rw [pow_mul]
  exact hb.trans_lt (pow_lt_pow_left₀ hstrict (by positivity) (Nat.ne_of_gt hd))

#print axioms choose_sum_exp_bound
#print axioms sauer_exponential_separation
end CriticalEntropy

-- Source module PrefixArithmetic

open scoped BigOperators
namespace CriticalEntropy

theorem prefix_conflict_of_pattern_bounds {θ : ℝ} (hθ : 0 < θ) :
    ∃ A : ℕ, 0 < A ∧ ∀ d : ℕ, 0 < d →
    ∀ (b : ℕ → ℝ) (p : ℝ),
      (∑ j ∈ Finset.range (A*d+1), b j^(A*d-j)*((A*d).choose j:ℝ)) ≤ p →
      p ≤ ∑ j ∈ Finset.Iic d, ((A*d).choose j:ℝ) →
      ∃ j < A*d, b j < θ := by
  obtain ⟨A,hA,hSep⟩ := sauer_exponential_separation hθ
  refine ⟨A,hA,fun d hd b p hLo hHi => ?_⟩
  by_contra! h
  have hPow : (1+θ)^(A*d) ≤
      ∑ j ∈ Finset.range (A*d+1), b j^(A*d-j)*((A*d).choose j:ℝ) := by
    rw [add_pow]
    apply Finset.sum_le_sum
    intro j hj
    simp only [one_pow,one_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    by_cases hlt : j < A*d
    · exact pow_le_pow_left₀ hθ.le (h j hlt) _
    · rw [Nat.sub_eq_zero_of_le (le_of_not_gt hlt),pow_zero,pow_zero]
  exact (not_lt_of_ge (hPow.trans (hLo.trans hHi))) (hSep d hd)

#print axioms prefix_conflict_of_pattern_bounds
end CriticalEntropy

-- Source module SauerPrefix

open scoped BigOperators
namespace CriticalEntropy
variable {R T A : Type*} [Fintype R] [Fintype T]

/-- Deterministic Sauer bound plus the posterior-replica lower bound yields an
order-d prefix with low probability of an opposite fresh sign. -/
theorem sauer_prefix_conflict {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (d : ℕ), 0 < d →
    ∀ (P : FiniteLaw R) (K : R → FiniteLaw T)
      (row : R → A → ℕ) (test : T → Option (A × ℕ)) (sign : T → Bool),
      (∀ r t, 0 < (K r).w t → realizes (row r) (test t) (sign t)) →
      (∀ S : Finset (A × ℕ), StrictShatters (Set.range row) S → S.card ≤ d) →
      ∃ j < C*d, oneStepConflict P K
        (oppConflict row test sign) (Fin j) < θ := by
  classical
  obtain ⟨C,hC,hgrowth⟩ := prefix_conflict_of_pattern_bounds hθ
  refine ⟨C,hC,fun d hd P K row test sign hK hdim => ?_⟩
  let n := C*d
  let W := P.observe (wordKernel (I := Fin n) K)
  let F (w : Fin n → T) := patterns (Set.range row) (fun i => test (w i))
  let b (j : ℕ) := oneStepConflict P K
    (oppConflict row test sign) (Fin j)
  let p := W.E (fun w => ((F w).card:ℝ))
  have hmask (S : Finset (Fin n)) :
      b S.card ^ (n-S.card) ≤ W.E (fun w =>
        if flipPattern (signsAt sign w) S ∈ F w then 1 else 0) := by
    let e := Equiv.sumCompl (fun i : Fin n => i ∈ S)
    have h := prefix_mask_at_split P K row test sign hK e S
      (fun x => x.2) (fun y => y.2)
    have hI : Fintype.card {i : Fin n // i ∈ S} = S.card := Fintype.card_coe S
    have hJ : Fintype.card {i : Fin n // i ∉ S} = n-S.card := by
      have hh := Fintype.card_congr e
      simp only [Fintype.card_sum,Fintype.card_fin,hI] at hh
      omega
    let q := Fintype.equivFin {i : Fin n // i ∈ S}
    have qe : {i : Fin n // i ∈ S} ≃ Fin S.card := q.trans (finCongr hI)
    dsimp only at h
    rw [oneStepConflict_reindex P K (oppConflict row test sign) qe, hJ] at h
    exact h
  have hsum := Finset.sum_le_sum (fun S (_ : S ∈ Finset.univ) => hmask S)
  have htotal := hsum.trans (E_pattern_indicator_sum W F (signsAt sign))
  have hreindex :
      (∑ S : Finset (Fin n), b S.card^(n-S.card)) =
      ∑ j ∈ Finset.range (n+1), b j^(n-j)*(n.choose j:ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to'
      (t := Finset.range (n+1))
      (fun S (_ : S ∈ Finset.univ) => Finset.mem_range.mpr (Nat.lt_succ_of_le
        (by simpa using (Finset.card_le_univ S)))) (fun j => b j^(n-j))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    change (∑ _ ∈ (Finset.univ : Finset (Finset (Fin n))).filter
      (fun S => S.card = j), b j^(n-j)) = _
    rw [show ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = j)) =
      Finset.powersetCard j (Finset.univ : Finset (Fin n)) by
        ext S
        simp]
    simp [Finset.card_powersetCard, mul_comm]
  rw [hreindex] at htotal
  have hupper : p ≤ ∑ j ∈ Finset.Iic d, (n.choose j:ℝ) := by
    calc
      p ≤ W.E (fun _ => ∑ j ∈ Finset.Iic d, (n.choose j:ℝ)) := by
        apply W.E_mono
        intro w
        have h := realized_patterns_sauer _ (fun i : Fin n => test (w i)) d hdim
        simp only [Fintype.card_fin] at h
        exact_mod_cast h
      _ = _ := W.E_const _
  exact hgrowth d hd b p htotal hupper

#print axioms sauer_prefix_conflict
end CriticalEntropy
