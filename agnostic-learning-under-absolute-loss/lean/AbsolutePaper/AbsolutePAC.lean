import Mathlib.Data.Real.Archimedean
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AbsolutePAC

variable {F : Type*} [Nonempty F]

noncomputable def objective (L fval : F → ℝ) (y : ℝ) : ℝ :=
  ⨅ f, L f + |fval f - y|

theorem objective_bddBelow (L fval : F → ℝ) (hL : ∀ f, 0 ≤ L f) (y : ℝ) :
    BddBelow (Set.range fun f => L f + |fval f - y|) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨f, rfl⟩
  exact add_nonneg (hL f) (abs_nonneg _)

theorem objective_le (L fval : F → ℝ) (hL : ∀ f, 0 ≤ L f) (y : ℝ) (f : F) :
    objective L fval y ≤ L f + |fval f - y| :=
  ciInf_le (objective_bddBelow L fval hL y) f

noncomputable def endpointPrediction (L fval : F → ℝ) (R : ℝ) : ℝ :=
  (objective L fval (-R) - objective L fval R) / 2

theorem endpoint_comparison (L fval : F → ℝ) (hL : ∀ f, 0 ≤ L f)
    {R : ℝ} (hf : ∀ f, fval f ∈ Set.Icc (-R) R) (y : ℝ) :
    |endpointPrediction L fval R - y| ≤
      R + objective L fval y - (objective L fval R + objective L fval (-R)) / 2 := by
  have h1 : objective L fval R + y - R ≤ objective L fval y := by
    apply le_ciInf
    intro f
    have h := objective_le L fval hL R f
    rw [abs_of_nonpos (sub_nonpos.mpr (hf f).2)] at h
    linarith [neg_abs_le (fval f - y)]
  have h2 : objective L fval (-R) - y - R ≤ objective L fval y := by
    apply le_ciInf
    intro f
    have h := objective_le L fval hL (-R) f
    rw [abs_of_nonneg (sub_nonneg.mpr (hf f).1)] at h
    linarith [le_abs_self (fval f - y)]
  rw [abs_le]
  constructor <;> unfold endpointPrediction <;> linarith

theorem endpoint_prediction_bounded (L fval : F → ℝ) (hL : ∀ f, 0 ≤ L f)
    {R : ℝ} (hf : ∀ f, fval f ∈ Set.Icc (-R) R) :
    endpointPrediction L fval R ∈ Set.Icc (-R) R := by
  have hp := endpoint_comparison L fval hL hf R
  have hm := endpoint_comparison L fval hL hf (-R)
  have hpu := le_trans (abs_nonneg _) hp
  have hmu := le_trans (abs_nonneg _) hm
  constructor <;> unfold endpointPrediction <;> linarith

theorem endpoint_equality (L fval : F → ℝ) (hL : ∀ f, 0 ≤ L f)
    {R : ℝ} (hf : ∀ f, fval f ∈ Set.Icc (-R) R) {y : ℝ} (hy : y = R ∨ y = -R) :
    |endpointPrediction L fval R - y| =
      R + objective L fval y - (objective L fval R + objective L fval (-R)) / 2 := by
  have hb := endpoint_prediction_bounded L fval hL hf
  rcases hy with rfl | rfl
  · rw [abs_of_nonpos (sub_nonpos.mpr hb.2)]
    unfold endpointPrediction
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hb.1)]
    unfold endpointPrediction
    ring

open scoped BigOperators

theorem telescope (loss potential : ℕ → ℝ) (R : ℝ) (m : ℕ)
    (hs : ∀ k < m, loss k ≤ R + potential (k+1) - potential k) :
    ∑ k ∈ Finset.range m, loss k ≤ m * R + potential m - potential 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ih (fun k hk => hs k (Nat.lt.step hk))
    have hl := hs m (Nat.lt_succ_self m)
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith

end AbsolutePAC

#print axioms AbsolutePAC.endpoint_comparison
#print axioms AbsolutePAC.endpoint_prediction_bounded
#print axioms AbsolutePAC.objective_le
#print axioms AbsolutePAC.endpoint_equality
#print axioms AbsolutePAC.telescope

namespace AbsolutePAC

open scoped BigOperators
variable {F I : Type*} [Nonempty F] [DecidableEq I]

noncomputable def empirical (S : Finset I) (value : F → I → ℝ) (label : I → ℝ) : ℝ :=
  ⨅ f, ∑ j ∈ S, |value f j - label j|

theorem empirical_update (S : Finset I) {i : I} (hi : i ∈ S)
    (value : F → I → ℝ) (label : I → ℝ) (y : ℝ) :
    empirical S value (Function.update label i y) =
      objective (fun f => ∑ j ∈ S.erase i, |value f j - label j|)
        (fun f => value f i) y := by
  unfold empirical objective
  congr 1
  funext f
  rw [← Finset.sum_erase_add _ _ hi]
  simp only [Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem endpoint_empirical_update (S : Finset I) {i : I} (hi : i ∈ S)
    (value : F → I → ℝ) (label : I → ℝ) {R : ℝ}
    (hf : ∀ f, value f i ∈ Set.Icc (-R) R) (y : ℝ) :
    |(empirical S value (Function.update label i (-R)) -
        empirical S value (Function.update label i R)) / 2 - y| ≤
      R + empirical S value (Function.update label i y) -
        (empirical S value (Function.update label i R) +
          empirical S value (Function.update label i (-R))) / 2 := by
  simp only [empirical_update S hi]
  exact endpoint_comparison _ _ (fun f => Finset.sum_nonneg fun j _ => abs_nonneg _) hf y

end AbsolutePAC

#print axioms AbsolutePAC.endpoint_empirical_update
#print axioms AbsolutePAC.empirical_update

namespace AbsolutePAC

open scoped BigOperators
variable {I : Type*} [DecidableEq I] [Fintype I]

def flipSign (i : I) : (I → Bool) ≃ (I → Bool) where
  toFun s := Function.update s i (!(s i))
  invFun s := Function.update s i (!(s i))
  left_inv s := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Function.update_of_ne h]
  right_inv s := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Function.update_of_ne h]

theorem sum_average_update (i : I) (G : (I → Bool) → ℝ) :
    (∑ s : I → Bool, (G (Function.update s i false) + G (Function.update s i true)) / 2)
      = ∑ s : I → Bool, G s := by
  have pointwise (s : I → Bool) :
      (G (Function.update s i false) + G (Function.update s i true)) / 2 =
        (G s + G (flipSign i s)) / 2 := by
    have he : Function.update s i (s i) = s := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [Function.update_of_ne hj]
    cases hi : s i with
    | false =>
      change _ = (G s + G (Function.update s i (!(s i)))) / 2
      rw [hi]
      simp only [Bool.not_false]
      have he' : Function.update s i false = s := hi ▸ he
      rw [he']
    | true => 
      change (G (Function.update s i false) + G (Function.update s i true)) / 2 =
        (G s + G (Function.update s i (!(s i)))) / 2
      rw [hi]
      simp only [Bool.not_true]
      have he' : Function.update s i true = s := hi ▸ he
      rw [he', add_comm (G (Function.update s i false)) (G s)]
  simp_rw [pointwise]
  rw [← Finset.sum_div, Finset.sum_add_distrib, (flipSign i).sum_comp G]
  ring

end AbsolutePAC

#print axioms AbsolutePAC.sum_average_update

namespace AbsolutePAC

open scoped BigOperators
variable {F : Type*} [Nonempty F] {m : ℕ}

def filling (R : ℝ) (label : Fin m → ℝ) (k : ℕ)
    (s : Fin m → Bool) (j : Fin m) : ℝ :=
  if (j : ℕ) < k then label j else if s j then R else -R

theorem filling_restore (R : ℝ) (label : Fin m → ℝ) (s : Fin m → Bool) (i : Fin m) :
    Function.update (filling R label i s) i (label i) =
      filling R label (i+1 : ℕ) s := by
  funext j
  by_cases h : j = i
  · subst j; simp [filling]
  · have hv : (j : ℕ) ≠ (i : ℕ) := fun he => h (Fin.ext he)
    rw [Function.update_of_ne h]
    have ht : ((j : ℕ) < (i+1 : ℕ)) ↔ ((j : ℕ) < (i : ℕ)) := by omega
    simp [filling, ht]

theorem filling_sign_update (R : ℝ) (label : Fin m → ℝ)
    (s : Fin m → Bool) (i : Fin m) (b : Bool) :
    Function.update (filling R label i s) i (if b then R else -R) =
      filling R label i (Function.update s i b) := by
  funext j
  by_cases h : j = i
  · subst j; simp [filling]
  · simp [filling, Function.update_of_ne h]

noncomputable def pathLoss (R : ℝ) (value : F → Fin m → ℝ)
    (label : Fin m → ℝ) (i : Fin m) (s : Fin m → Bool) : ℝ :=
  |(empirical Finset.univ value (Function.update (filling R label i s) i (-R)) -
        empirical Finset.univ value (Function.update (filling R label i s) i R)) / 2 -
      label i|

theorem fixed_order_step (R : ℝ) (value : F → Fin m → ℝ)
    (hf : ∀ f i, value f i ∈ Set.Icc (-R) R) (label : Fin m → ℝ) (i : Fin m) :
    (∑ s, pathLoss R value label i s) ≤
      (Fintype.card (Fin m → Bool) : ℝ) * R +
      (∑ s, empirical Finset.univ value (filling R label (i+1 : ℕ) s)) -
      (∑ s, empirical Finset.univ value (filling R label i s)) := by
  let G : (Fin m → Bool) → ℝ := fun s =>
    empirical Finset.univ value (filling R label i s)
  have hp (s : Fin m → Bool) :
      pathLoss R value label i s ≤
        R + empirical Finset.univ value (filling R label (i+1 : ℕ) s) -
          (G (Function.update s i false) + G (Function.update s i true)) / 2 := by
    have h := endpoint_empirical_update Finset.univ (Finset.mem_univ i) value
      (filling R label i s) (fun f => hf f i) (label i)
    rw [filling_restore] at h
    change _ ≤ R + _ - (G (Function.update s i false) + G (Function.update s i true)) / 2
    simp only [G, ← filling_sign_update, Bool.false_eq_true, if_false, if_true]
    unfold pathLoss
    linarith [h]
  calc
    _ ≤ ∑ s, (R + empirical Finset.univ value (filling R label (i+1 : ℕ) s) -
          (G (Function.update s i false) + G (Function.update s i true)) / 2) :=
      Finset.sum_le_sum fun s _ => hp s
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_average_update]
      simp [G, nsmul_eq_mul]

end AbsolutePAC

#print axioms AbsolutePAC.fixed_order_step

namespace AbsolutePAC

open scoped BigOperators
variable {F : Type*} [Nonempty F] {m : ℕ}

theorem filling_end (R : ℝ) (label : Fin m → ℝ) (s : Fin m → Bool) :
    filling R label m s = label := by
  funext i
  simp [filling, i.isLt]

theorem fixed_order_restoration (R : ℝ) (value : F → Fin m → ℝ)
    (hf : ∀ f i, value f i ∈ Set.Icc (-R) R) (label : Fin m → ℝ) :
    (∑ i, ∑ s, pathLoss R value label i s) ≤
      m * ((Fintype.card (Fin m → Bool) : ℝ) * R) +
      (Fintype.card (Fin m → Bool) : ℝ) * empirical Finset.univ value label -
      (∑ s, empirical Finset.univ value (filling R label 0 s)) := by
  let loss (k : ℕ) : ℝ :=
    if hk : k < m then ∑ s, pathLoss R value label ⟨k, hk⟩ s else 0
  let potential (k : ℕ) : ℝ :=
    ∑ s, empirical Finset.univ value (filling R label k s)
  have ht := telescope loss potential ((Fintype.card (Fin m → Bool) : ℝ) * R) m
    (fun k hk => by
      simpa [loss, potential, hk] using fixed_order_step R value hf label ⟨k,hk⟩)
  rw [← Fin.sum_univ_eq_sum_range] at ht
  simpa [loss, potential, filling_end, nsmul_eq_mul] using ht

end AbsolutePAC

#print axioms AbsolutePAC.fixed_order_restoration

namespace AbsolutePAC

open scoped BigOperators
variable {F I : Type*} [Nonempty F] [DecidableEq I]

def signReal (b : Bool) : ℝ := if b then 1 else -1

noncomputable def support (S : Finset I) (value : F → I → ℝ) (s : I → Bool) : ℝ :=
  ⨆ f, ∑ j ∈ S, signReal (s j) * value f j

theorem initial_potential (S : Finset I) (value : F → I → ℝ) (s : I → Bool)
    {R : ℝ} (hf : ∀ f j, value f j ∈ Set.Icc (-R) R) :
    empirical S value (fun j => if s j then R else -R) =
      (S.card : ℝ) * R - support S value s := by
  have each f j : |value f j - (if s j then R else -R)| =
      R - signReal (s j) * value f j := by
    cases h : s j with
    | false =>
      simp only [h, signReal, Bool.false_eq_true, if_false]
      rw [abs_of_nonneg (sub_nonneg.mpr (hf f j).1)]
      ring
    | true =>
      simp [h, signReal, abs_of_nonpos (sub_nonpos.mpr (hf f j).2), neg_sub]
  have sum_each (f : F) : (∑ j ∈ S, |value f j - (if s j then R else -R)|) =
      (S.card : ℝ) * R - ∑ j ∈ S, signReal (s j) * value f j := by
    simp_rw [each]
    rw [Finset.sum_sub_distrib]
    simp [nsmul_eq_mul]
  have hb : BddAbove (Set.range fun f : F => ∑ j ∈ S, signReal (s j) * value f j) := by
    refine ⟨(S.card : ℝ) * R, ?_⟩
    rintro _ ⟨f,rfl⟩
    have hh : 0 ≤ ∑ j ∈ S, |value f j - (if s j then R else -R)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [sum_each] at hh
    linarith
  have hl : BddBelow (Set.range fun f : F =>
      ∑ j ∈ S, |value f j - (if s j then R else -R)|) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨f,rfl⟩
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply le_antisymm
  · unfold support
    have h : (⨆ f : F, ∑ j ∈ S, signReal (s j) * value f j) ≤
        (S.card : ℝ) * R - empirical S value (fun j => if s j then R else -R) := by
      apply ciSup_le
      intro f
      have h := ciInf_le hl f
      rw [sum_each] at h
      unfold empirical
      linarith
    linarith
  · unfold empirical support
    apply le_ciInf
    intro f
    rw [sum_each]
    exact sub_le_sub_left (le_ciSup hb f) _

end AbsolutePAC

#print axioms AbsolutePAC.initial_potential

namespace AbsolutePAC

open scoped BigOperators
variable {F : Type*} [Nonempty F] {m : ℕ}

theorem fixed_order_regret (R : ℝ) (value : F → Fin m → ℝ)
    (hf : ∀ f i, value f i ∈ Set.Icc (-R) R) (label : Fin m → ℝ) :
    (∑ i, ∑ s, pathLoss R value label i s) ≤
      (Fintype.card (Fin m → Bool) : ℝ) * empirical Finset.univ value label +
      (∑ s : Fin m → Bool, support Finset.univ value s) := by
  have h := fixed_order_restoration R value hf label
  have hinitial (s : Fin m → Bool) :
      empirical Finset.univ value (filling R label 0 s) =
        (m : ℝ) * R - support Finset.univ value s := by
    simpa [filling] using initial_potential Finset.univ value s hf
  simp_rw [hinitial] at h
  rw [Finset.sum_sub_distrib] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  convert h using 1 <;> ring

end AbsolutePAC

#print axioms AbsolutePAC.fixed_order_regret

namespace AbsolutePAC

open scoped BigOperators
variable {I : Type*} [DecidableEq I] [Fintype I]

theorem mean_endpoint_loss_lower (A : (I → Bool) → ℝ) (i : I) (R : ℝ)
    (hA : ∀ (s : I → Bool) (b : Bool), A (Function.update s i b) = A s) :
    (Fintype.card (I → Bool) : ℝ) * R ≤
      ∑ s : I → Bool, |A s - (if s i then R else -R)| := by
  let G : (I → Bool) → ℝ := fun s => |A s - (if s i then R else -R)|
  have hp (s : I → Bool) :
      R ≤ (G (Function.update s i false) + G (Function.update s i true)) / 2 := by
    simp only [G, Function.update_self, hA, Bool.false_eq_true, if_false, if_true]
    linarith [le_abs_self (A s - -R), neg_abs_le (A s - R)]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (I → Bool))) fun s _ => hp s
  rw [sum_average_update] at hs
  simpa [G, nsmul_eq_mul] using hs

end AbsolutePAC

#print axioms AbsolutePAC.mean_endpoint_loss_lower

namespace AbsolutePAC

open scoped BigOperators
variable {F I : Type*} [Nonempty F] [DecidableEq I] [Fintype I]

theorem mean_endpoint_regret_lower (value : F → I → ℝ) {R : ℝ}
    (hf : ∀ f i, value f i ∈ Set.Icc (-R) R) (A : I → (I → Bool) → ℝ)
    (hA : ∀ (i : I) (s : I → Bool) (b : Bool), A i (Function.update s i b) = A i s) :
    (∑ s : I → Bool, support Finset.univ value s) ≤
      ∑ s : I → Bool, ((∑ i : I, |A i s - (if s i then R else -R)|) -
        empirical Finset.univ value (fun j => if s j then R else -R)) := by
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset I))
    fun i _ => mean_endpoint_loss_lower (A i) i R (hA i)
  rw [Finset.sum_comm] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  simp_rw [initial_potential Finset.univ value _ hf]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  nlinarith only [hs]

end AbsolutePAC

#print axioms AbsolutePAC.mean_endpoint_regret_lower

namespace AbsolutePAC

open scoped BigOperators
variable {F : Type*} [Nonempty F] {m : ℕ}

theorem perm_empirical (π : Equiv.Perm (Fin m)) (value : F → Fin m → ℝ)
    (label : Fin m → ℝ) :
    empirical Finset.univ (fun f i => value f (π i)) (label ∘ π) =
      empirical Finset.univ value label := by
  unfold empirical
  congr 1
  funext f
  exact Equiv.sum_comp π (fun i => |value f i - label i|)

theorem perm_support (π : Equiv.Perm (Fin m)) (value : F → Fin m → ℝ)
    (s : Fin m → Bool) :
    support Finset.univ (fun f i => value f (π i)) (s ∘ π) =
      support Finset.univ value s := by
  unfold support
  congr 1
  funext f
  exact Equiv.sum_comp π (fun i => signReal (s i) * value f i)

theorem perm_regret (π : Equiv.Perm (Fin m)) (R : ℝ)
    (value : F → Fin m → ℝ) (hf : ∀ f i, value f i ∈ Set.Icc (-R) R)
    (label : Fin m → ℝ) :
    (∑ i, ∑ s, pathLoss R (fun f j => value f (π j)) (label ∘ π) i s) ≤
      (Fintype.card (Fin m → Bool) : ℝ) * empirical Finset.univ value label +
      (∑ s : Fin m → Bool, support Finset.univ value s) := by
  have h := fixed_order_regret R (fun f i => value f (π i)) (fun f i => hf f (π i))
    (label ∘ π)
  rw [perm_empirical] at h
  have hs : (∑ s : Fin m → Bool, support Finset.univ (fun f i => value f (π i)) s)
      = ∑ s : Fin m → Bool, support Finset.univ value s := by
    let E : (Fin m → Bool) ≃ (Fin m → Bool) := {
      toFun := fun s => s ∘ π
      invFun := fun s => s ∘ π.symm
      left_inv := by intro s; funext i; simp
      right_inv := by intro s; funext i; simp }
    rw [← E.sum_comp]
    exact Finset.sum_congr rfl fun s _ => perm_support π value s
  rwa [hs] at h

theorem sum_perm_regret (R : ℝ)
    (value : F → Fin m → ℝ) (hf : ∀ f i, value f i ∈ Set.Icc (-R) R)
    (label : Fin m → ℝ) :
    (∑ π : Equiv.Perm (Fin m), ∑ i, ∑ s,
       pathLoss R (fun f j => value f (π j)) (label ∘ π) i s) ≤
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
        ((Fintype.card (Fin m → Bool) : ℝ) * empirical Finset.univ value label +
         (∑ s : Fin m → Bool, support Finset.univ value s)) := by
  classical
  simpa [nsmul_eq_mul] using
    Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
      (fun π _ => perm_regret π R value hf label)

end AbsolutePAC

#print axioms AbsolutePAC.sum_perm_regret

namespace AbsolutePAC

open scoped BigOperators
variable {F : Type*} [Nonempty F] {m : ℕ}

noncomputable def pathPrediction (R : ℝ) (value : F → Fin m → ℝ)
    (label : Fin m → ℝ) (i : Fin m) (s : Fin m → Bool) : ℝ :=
  (empirical Finset.univ value (Function.update (filling R label i s) i (-R)) -
   empirical Finset.univ value (Function.update (filling R label i s) i R)) / 2

theorem pathPrediction_ignores_label (R : ℝ) (value : F → Fin m → ℝ)
    (label : Fin m → ℝ) (i : Fin m) (s : Fin m → Bool) (y : ℝ) :
    pathPrediction R value (Function.update label i y) i s =
      pathPrediction R value label i s := by
  have h : filling R (Function.update label i y) i s = filling R label i s := by
    funext j
    by_cases hj : j = i
    · subst j; simp [filling]
    · simp [filling, Function.update_of_ne hj]
  simp [pathPrediction, h]

theorem pathPrediction_ignores_sign (R : ℝ) (value : F → Fin m → ℝ)
    (label : Fin m → ℝ) (i : Fin m) (s : Fin m → Bool) (b : Bool) :
    pathPrediction R value label i (Function.update s i b) =
      pathPrediction R value label i s := by
  have h (z : ℝ) :
      Function.update (filling R label i (Function.update s i b)) i z =
        Function.update (filling R label i s) i z := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [filling, Function.update_of_ne hj]
  simp only [pathPrediction, h]

end AbsolutePAC

#print axioms AbsolutePAC.pathPrediction_ignores_label
#print axioms AbsolutePAC.pathPrediction_ignores_sign

namespace AbsolutePAC

open scoped BigOperators
variable {F : Type*} [Nonempty F] {m : ℕ}

abbrev Seed (m : ℕ) := Equiv.Perm (Fin m) × (Fin m → Bool)

noncomputable def seededPrediction (R : ℝ) (v : F → Fin m → ℝ)
    (y : Fin m → ℝ) (i : Fin m) (u : Seed m) : ℝ :=
  pathPrediction R (fun f j => v f (u.1 j)) (y ∘ u.1) (u.1.symm i) u.2

noncomputable def averagedPrediction (R : ℝ) (v : F → Fin m → ℝ)
    (y : Fin m → ℝ) (i : Fin m) : ℝ :=
  (∑ u : Seed m, seededPrediction R v y i u) / Fintype.card (Seed m)

theorem seedCard_pos (m : ℕ) : 0 < (Fintype.card (Seed m) : ℝ) := by
  letI : Nonempty (Seed m) := ⟨(Equiv.refl _,fun _ => false)⟩
  exact_mod_cast Fintype.card_pos

theorem seededPrediction_ignores_label (R : ℝ) (v : F → Fin m → ℝ)
    (y : Fin m → ℝ) (i : Fin m) (u : Seed m) (a : ℝ) :
    seededPrediction R v (Function.update y i a) i u = seededPrediction R v y i u := by
  have h : Function.update y i a ∘ u.1 =
      Function.update (y ∘ u.1) (u.1.symm i) a := by
    funext j
    by_cases hj : j = u.1.symm i
    · subst j
      simp only [Function.comp_apply, Function.update_self]
      have hi : u.1 (u.1.symm i) = i := Equiv.apply_symm_apply u.1 i
      rw [hi, Function.update_self]
    · have hji : u.1 j ≠ i :=
        fun e => hj (u.1.eq_symm_apply.mpr e)
      simp [Function.comp_apply, Function.update_of_ne hji, Function.update_of_ne hj]
  simp only [seededPrediction,h,pathPrediction_ignores_label]

theorem averagedPrediction_ignores_label (R : ℝ) (v : F → Fin m → ℝ)
    (y : Fin m → ℝ) (i : Fin m) (a : ℝ) :
    averagedPrediction R v (Function.update y i a) i = averagedPrediction R v y i := by
  simp [averagedPrediction, seededPrediction_ignores_label]

theorem average_abs_le {T : Type*} [Fintype T] [Nonempty T] (g : T → ℝ) (y : ℝ) :
    |(∑ t, g t) / Fintype.card T - y| ≤ (∑ t, |g t - y|) / Fintype.card T := by
  have hc : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  have he : (∑ t : T, g t) / (Fintype.card T : ℝ) - y =
        (∑ t : T, (g t - y)) / (Fintype.card T : ℝ) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp
  rw [he, abs_div, abs_of_pos hc]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hc.le

theorem total_seeds_loss (R : ℝ) (v : F → Fin m → ℝ) (y : Fin m → ℝ) :
    (∑ i, ∑ u : Seed m, |seededPrediction R v y i u - y i|) =
      ∑ π : Equiv.Perm (Fin m), ∑ i, ∑ s,
        pathLoss R (fun f j => v f (π j)) (y ∘ π) i s := by
  rw [Finset.sum_comm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun π _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Equiv.sum_comp π (fun i => |seededPrediction R v y i (π,s) - y i|)]
  apply Finset.sum_congr rfl
  intro i _
  simp [seededPrediction,pathLoss,pathPrediction]

theorem averagedPrediction_regret_upper (R : ℝ) (v : F → Fin m → ℝ)
    (hf : ∀ f i, v f i ∈ Set.Icc (-R) R) (y : Fin m → ℝ) :
    (∑ i, |averagedPrediction R v y i - y i|) - empirical Finset.univ v y ≤
      (∑ s : Fin m → Bool, support Finset.univ v s) /
        Fintype.card (Fin m → Bool) := by
  letI : Nonempty (Seed m) := ⟨(Equiv.refl _,fun _ => false)⟩
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
    fun i _ => average_abs_le (seededPrediction R v y i) (y i)
  rw [← Finset.sum_div, total_seeds_loss] at h
  have hh := (le_div_iff₀ (seedCard_pos m)).mp h
  have hp := sum_perm_regret R v hf y
  have hle := hh.trans hp
  change (∑ i, |averagedPrediction R v y i - y i|) * (Fintype.card (Seed m) : ℝ) ≤ _ at hle
  rw [show (Fintype.card (Seed m) : ℝ) =
    (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * (Fintype.card (Fin m → Bool) : ℝ) by
      simp [Seed]] at hle
  have hπ : 0 < (Fintype.card (Equiv.Perm (Fin m)) : ℝ) := by
    letI : Nonempty (Equiv.Perm (Fin m)) := ⟨Equiv.refl _⟩
    exact_mod_cast Fintype.card_pos
  have hs : 0 < (Fintype.card (Fin m → Bool) : ℝ) := by
    letI : Nonempty (Fin m → Bool) := ⟨fun _ => false⟩
    exact_mod_cast Fintype.card_pos
  apply (le_div_iff₀ hs).mpr
  apply (mul_le_mul_left hπ).mp
  nlinarith only [hle]

end AbsolutePAC

#print axioms AbsolutePAC.averagedPrediction_regret_upper

namespace AbsolutePAC

open scoped BigOperators
variable {F : Type*} [Nonempty F] {m : ℕ}

noncomputable def width (v : F → Fin m → ℝ) : ℝ :=
  (∑ s : Fin m → Bool, support Finset.univ v s) / Fintype.card (Fin m → Bool)

def LeaveOneOut (A : (Fin m → ℝ) → Fin m → ℝ) : Prop :=
  ∀ y i a, A (Function.update y i a) i = A y i

noncomputable def regret (v : F → Fin m → ℝ)
    (A : (Fin m → ℝ) → Fin m → ℝ) (y : Fin m → ℝ) : ℝ :=
  (∑ i, |A y i - y i|) - empirical Finset.univ v y

theorem deterministic_minimax (v : F → Fin m → ℝ) {R : ℝ}
    (hR : 0 ≤ R) (hf : ∀ f i, v f i ∈ Set.Icc (-R) R) :
    (∃ A, LeaveOneOut A ∧ ∀ y, regret v A y ≤ width v) ∧
    (∀ A, LeaveOneOut A → ∃ y, (∀ i, y i ∈ Set.Icc (-R) R) ∧ width v ≤ regret v A y) := by
  constructor
  · exact ⟨averagedPrediction R v, averagedPrediction_ignores_label R v,
      averagedPrediction_regret_upper R v hf⟩
  · intro A hA
    let labels (s : Fin m → Bool) (i : Fin m) : ℝ := if s i then R else -R
    have hi (i : Fin m) (s : Fin m → Bool) (b : Bool) :
        A (labels (Function.update s i b)) i = A (labels s) i := by
      have eq : labels (Function.update s i b) =
          Function.update (labels s) i (if b then R else -R) := by
        funext j
        by_cases h : j = i
        · subst j; simp [labels]
        · simp [labels, Function.update_of_ne h]
      rw [eq, hA]
    have hl : (∑ s : Fin m → Bool, support Finset.univ v s) ≤
        ∑ s : Fin m → Bool, regret v A (labels s) :=
      mean_endpoint_regret_lower v hf (fun i s => A (labels s) i) hi
    letI : Nonempty (Fin m → Bool) := ⟨fun _ => false⟩
    have hc : 0 < (Fintype.card (Fin m → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
    have hw : (∑ _ : Fin m → Bool, width v) =
        ∑ s : Fin m → Bool, support Finset.univ v s := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      unfold width
      field_simp
    rw [← hw] at hl
    obtain ⟨s, _, hs⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hl
    refine ⟨labels s, ?_, hs⟩
    intro i
    cases h : s i <;> simp [labels, h, hR, neg_nonpos.mpr hR] <;> linarith

end AbsolutePAC

#print axioms AbsolutePAC.deterministic_minimax
