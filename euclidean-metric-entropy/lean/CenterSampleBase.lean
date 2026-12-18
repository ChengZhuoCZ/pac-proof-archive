import CenterAdaptive
import ShellInfrastructure

-- Source: CenterTableSizes

namespace CenterCount

/-- The revealed coordinates do not consume more than half the permitted
energy on the sampled table at the original dimension-free table length. -/
theorem sampled_reveal_budget {N K B τ σ δ C : ℝ}
    (hN : 0 < N) (hK : 0 ≤ K) (hB : 1 ≤ B)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hτσ : τ ≤ σ) (hδ : 0 < δ)
    (hC : 400 / (Real.exp 1 ^ 4 * δ) ≤ C)
    (hN' : C * (Real.exp 1 * B / τ) ^ 4 * K ≤ N) :
    200 * K * B^2 / N ≤ δ * σ / 2 := by
  have hσ : 0 < σ := hτ.trans_le hτσ
  have hB' : 0 < B := by linarith
  have hCs := (div_le_iff₀ (show 0 < Real.exp 1 ^ 4 * δ by positivity)).mp hC
  have hτ₄ : τ^4 ≤ τ := by
    have h1 := pow_le_pow_of_le_one hτ.le hτ' (show (1 : ℕ) ≤ 4 by omega)
    simpa using h1
  have hB₂ : 1 ≤ B^2 := one_le_pow₀ hB
  have hB₄ : 0 ≤ B^4 := by positivity
  have hgeometry : B^2 * τ^4 ≤ B^4 * σ := by
    have h1 := mul_le_mul_of_nonneg_left (hτ₄.trans hτσ) (show 0 ≤ B^2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hB₂ (show 0 ≤ B^2 * σ by positivity)
    nlinarith
  have hτ₄pos : 0 < τ^4 := pow_pos hτ 4
  have hN'' : C * (Real.exp 1 ^ 4 * B^4) * K ≤ N * τ^4 := by
    have h := mul_le_mul_of_nonneg_right hN' hτ₄pos.le
    rw [div_pow, mul_pow] at h
    have he : C * (Real.exp 1 ^ 4 * B^4 / τ^4) * K * τ^4 =
        C * (Real.exp 1 ^ 4 * B^4) * K := by
      field_simp
      <;> ring
    rwa [he] at h
  have hNσ := mul_le_mul_of_nonneg_right hN'' (show 0 ≤ δ*σ by positivity)
  have hCs' := mul_le_mul_of_nonneg_right hCs (show 0 ≤ B^4 * K * σ by positivity)
  have hg := mul_le_mul_of_nonneg_right hgeometry (show 0 ≤ 400*K by positivity)
  have hfinal : 400*K*B^2*τ^4 ≤ (δ*σ*N)*τ^4 := by nlinarith [hNσ,hCs',hg]
  have hh := (mul_le_mul_right hτ₄pos).mp hfinal
  apply (div_le_iff₀ hN).mpr
  nlinarith

end CenterCount
#print axioms CenterCount.sampled_reveal_budget

namespace CenterCount

theorem sampled_exact_size {C B τ σ : ℝ} {k : ℕ}
    (hC : 1 ≤ C) (hB : 1 ≤ B) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hτσ : τ ≤ σ) (hk : 1 ≤ k) :
    let u := Real.exp 1 * B / τ
    let N := ⌈C*u^4*k⌉₊
    B ≤ u ∧ 1 ≤ u ∧ k ≤ N ∧ (N : ℝ) ≤ 2*C*u^4*k ∧
      C*u^4*k ≤ (N : ℝ) ∧ C*u^2*k ≤ (N : ℝ)*σ/B^2 := by
  dsimp only
  let u := Real.exp 1 * B / τ
  let Z := C*u^4*(k : ℝ)
  have hB₀ : 0 < B := by linarith
  have hσ : 0 < σ := hτ.trans_le hτσ
  have hBk : B ≤ u := (le_div_iff₀ hτ).mpr (by
    have h₁ := mul_le_mul_of_nonneg_left hτ' hB₀.le
    have h₂ := mul_le_mul_of_nonneg_right (Real.one_le_exp (by norm_num : (0:ℝ)≤1)) hB₀.le
    linarith)
  have hu : 1 ≤ u := hB.trans hBk
  have hu₄ : 1 ≤ u^4 := one_le_pow₀ hu
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hZk : (k : ℝ) ≤ Z := by
    dsimp [Z]
    have hh : (1 : ℝ) ≤ C*u^4 := by nlinarith [mul_nonneg (show 0≤C-1 by linarith) (show 0≤u^4-1 by linarith)]
    simpa using mul_le_mul_of_nonneg_right hh (show 0 ≤ (k : ℝ) by positivity)
  have hZ₁ : 1 ≤ Z := hk'.trans hZk
  have hceil : Z ≤ (⌈Z⌉₊ : ℝ) := Nat.le_ceil _
  refine ⟨hBk, hu, ?_, ?_, hceil, ?_⟩
  · exact_mod_cast hZk.trans hceil
  · have h := Nat.ceil_lt_add_one (show 0 ≤ Z by linarith)
    change (⌈Z⌉₊ : ℝ) ≤ 2*C*u^4*k
    dsimp [Z] at h hZ₁
    nlinarith
  · have hτ₂ : τ^2 ≤ σ := (by nlinarith [mul_nonneg hτ.le (show 0 ≤ 1-τ by linarith)] : τ^2 ≤ τ).trans hτσ
    have he : 1 ≤ (Real.exp 1)^2 := one_le_pow₀ (Real.one_le_exp (by norm_num))
    have huσ : B^2 ≤ u^2*σ := by
      dsimp [u]
      rw [div_pow, mul_pow, div_mul_eq_mul_div]
      apply (le_div_iff₀ (sq_pos_of_pos hτ)).mpr
      have h₁ := mul_le_mul_of_nonneg_left hτ₂ (sq_nonneg B)
      have h₂ := mul_le_mul_of_nonneg_right he (show 0 ≤ B^2*σ by positivity)
      nlinarith only [h₁,h₂]
    have ht := mul_le_mul_of_nonneg_left huσ (show 0 ≤ C*u^2*k by positivity)
    have hh := mul_le_mul_of_nonneg_right hceil hσ.le
    apply (le_div_iff₀ (sq_pos_of_pos hB₀)).mpr
    dsimp [Z] at hh
    nlinarith only [ht,hh]

end CenterCount
#print axioms CenterCount.sampled_exact_size

-- Source: CenterTableReveal

open scoped BigOperators
namespace CenterCount

/-- Pointwise bound for the contribution of the at most 2k revealed table
slots, even though the error profile may depend on their entries. -/
theorem revealed_energy_bound {A : Type*} (L : Finset A) (e : A → ℝ)
    {k B : ℝ} (hB : 0 ≤ B) (hk : (L.card : ℝ) ≤ 2*k)
    (he : ∀ j ∈ L, 0 ≤ e j ∧ e j ≤ 10*B) :
    (∑ j ∈ L, (e j)^2) ≤ 200*k*B^2 := by
  calc
    _ ≤ ∑ j ∈ L, (10*B)^2 := Finset.sum_le_sum (fun j hj =>
      pow_le_pow_left₀ (he j hj).1 (he j hj).2 2)
    _ = (L.card : ℝ)*(10*B)^2 := by simp
    _ ≤ (2*k)*(10*B)^2 := mul_le_mul_of_nonneg_right hk (sq_nonneg (10*B))
    _ = _ := by ring

theorem oversized_energy_forces_hidden {A : Type*} [Fintype A] [DecidableEq A]
    (L : Finset A) (e : A → ℝ) {n w : ℝ} (hn : 0 < n)
    (hknown : (∑ j ∈ L, (e j)^2) / n ≤ w/2)
    (hbad : w < (∑ j, (e j)^2) / n) :
    n*(w/2) < ∑ j ∈ (Finset.univ \ L), (e j)^2 := by
  classical
  have hpart : (∑ j ∈ (Finset.univ \ L), (e j)^2) + (∑ j ∈ L, (e j)^2) =
      ∑ j, (e j)^2 := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset (Finset.subset_univ L)]
  have hk := (div_le_iff₀ hn).mp hknown
  have hb := (lt_div_iff₀ hn).mp hbad
  nlinarith

end CenterCount
#print axioms CenterCount.revealed_energy_bound
#print axioms CenterCount.oversized_energy_forces_hidden

-- Source: CenterConcentration

open scoped BigOperators
namespace CenterCount
open CriticalEntropy FiniteLaw

theorem exp_unit_chord {x : ℝ} (s : ℝ) (hx : 0 ≤ x) (h₁ : x ≤ 1) :
    Real.exp (s*x) ≤ 1 + (Real.exp s - 1)*x := by
  -- Divide by exp(s*x); the two tangent-line errors cancel.
  have hlow := Real.add_one_le_exp (-(s*x))
  have hhigh := Real.add_one_le_exp (s*(1-x))
  have hl := mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr h₁)
  have hh := mul_le_mul_of_nonneg_left hhigh hx
  have h : 1 ≤ (1-x)*Real.exp (-(s*x)) + x*Real.exp (s*(1-x)) := by
    nlinarith only [hl,hh]
  have hp := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (s*x))
  have hl' : Real.exp (-(s*x)) * Real.exp (s*x) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hh' : Real.exp (s*(1-x)) * Real.exp (s*x) = Real.exp s := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ ((1-x)*Real.exp (-(s*x)) + x*Real.exp (s*(1-x)))*Real.exp (s*x) := by simpa using hp
    _ = 1 + (Real.exp s-1)*x := by rw [add_mul, mul_assoc, mul_assoc, hl', hh']; ring

theorem bounded_exp_moment {X : Type*} [Fintype X] (Q : FiniteLaw X)
    (f : X → ℝ) (s : ℝ) (hf : ∀ i, 0 ≤ f i) (h₁ : ∀ i, f i ≤ 1) :
    Q.E (fun i => Real.exp (s*f i)) ≤
      Real.exp ((Real.exp s - 1)*Q.E f) := by
  calc
    _ ≤ Q.E (fun i => 1+(Real.exp s-1)*f i) :=
      Q.E_mono (fun i => exp_unit_chord s (hf i) (h₁ i))
    _ = 1+(Real.exp s-1)*Q.E f := by rw [Q.E_add, Q.E_smul, Q.E_const]
    _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp ((Real.exp s-1)*Q.E f)

/-- The negative logarithm of two gives the pair-separation concentration. -/
theorem pair_lower_tail {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (Q : FiniteLaw X) (f : X → ℝ) (t : ℝ)
    (hf : ∀ i, 0 ≤ f i) (h₁ : ∀ i, f i ≤ 1) :
    (pi (κ := J) (fun _ => Q)).mass (Finset.univ.filter
      (fun w : J → X => (∑ i, Real.log 2 * f (w i)) ≤ t)) ≤
        Real.exp (t - (Fintype.card J : ℝ) * Q.E f / 2) := by
  classical
  have he := bounded_exp_moment Q f (-Real.log 2) hf h₁
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)] at he
  have he' : Q.E (fun i => Real.exp (-(Real.log 2 * f i))) ≤ Real.exp (-(Q.E f) / 2) := by
    have hx : ((2 : ℝ)⁻¹ - 1) * Q.E f = -(Q.E f) / 2 := by norm_num <;> ring
    rw [hx] at he
    simpa only [neg_mul] using he
  have hp := pow_le_pow_left₀ (Q.E_nonneg (fun _ => Real.exp_nonneg _)) he' (Fintype.card J)
  refine (iid_lower_tail_exp (I := J) Q (fun i => Real.log 2 * f i) t).trans ?_
  refine (mul_le_mul_of_nonneg_left hp (Real.exp_nonneg t)).trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

/-- The positive logarithm of two gives the unrevealed-slot concentration. -/
theorem profile_upper_tail {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (Q : FiniteLaw X) (f : X → ℝ) (t : ℝ)
    (hf : ∀ i, 0 ≤ f i) (h₁ : ∀ i, f i ≤ 1) :
    (pi (κ := J) (fun _ => Q)).mass (Finset.univ.filter
      (fun w : J → X => t ≤ ∑ i, Real.log 2 * f (w i))) ≤
        Real.exp (-t + (Fintype.card J : ℝ) * Q.E f) := by
  classical
  have he := bounded_exp_moment Q f (Real.log 2) hf h₁
  rw [Real.exp_log (by norm_num : (0:ℝ) < 2)] at he
  have he' : Q.E (fun i => Real.exp (Real.log 2 * f i)) ≤ Real.exp (Q.E f) := by
    convert he using 1 <;> ring
  have hp := pow_le_pow_left₀ (Q.E_nonneg (fun _ => Real.exp_nonneg _)) he' (Fintype.card J)
  refine (iid_upper_tail_exp (I := J) Q (fun i => Real.log 2 * f i) t).trans ?_
  refine (mul_le_mul_of_nonneg_left hp (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]

end CenterCount
#print axioms CenterCount.exp_unit_chord
#print axioms CenterCount.bounded_exp_moment
#print axioms CenterCount.pair_lower_tail
#print axioms CenterCount.profile_upper_tail

namespace CenterCount
open CriticalEntropy FiniteLaw

theorem pair_table_normalized_bad
    {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (Q : FiniteLaw X) (f : X → ℝ) (a : ℝ)
    (hf : ∀ i, 0 ≤ f i) (h₁ : ∀ i, f i ≤ 1)
    (ha : a ≤ Q.E f) :
    (pi (κ := J) (fun _ => Q)).mass (Finset.univ.filter
      (fun w : J → X => (∑ i, f (w i)) ≤ (Fintype.card J : ℝ) * a / 2)) ≤
        Real.exp (-(1 - Real.log 2) * (Fintype.card J : ℝ) * a / 2) := by
  classical
  let t := Real.log 2 * ((Fintype.card J : ℝ) * a / 2)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heq : (Finset.univ.filter (fun w : J → X =>
      (∑ i, f (w i)) ≤ (Fintype.card J : ℝ) * a / 2)) =
      Finset.univ.filter (fun w : J → X => (∑ i, Real.log 2 * f (w i)) ≤ t) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Finset.mul_sum, mul_le_mul_left hlog]
  rw [heq]
  refine (pair_lower_tail (J := J) Q f t hf h₁).trans ?_
  apply Real.exp_le_exp.mpr
  dsimp [t]
  have hμ := mul_le_mul_of_nonneg_left ha (show (0 : ℝ) ≤ Fintype.card J by positivity)
  nlinarith

theorem profile_table_normalized_bad
    {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (Q : FiniteLaw X) (f : X → ℝ) (N : ℕ) (ξ : ℝ)
    (hf : ∀ i, 0 ≤ f i) (h₁ : ∀ i, f i ≤ 1)
    (hN : Fintype.card J ≤ N) (hξ : 0 ≤ ξ) (hmean : Q.E f ≤ ξ/8) :
    (pi (κ := J) (fun _ => Q)).mass (Finset.univ.filter
      (fun w : J → X => (N : ℝ) * ξ / 2 ≤ (∑ i, f (w i)))) ≤
        Real.exp (-(4 * Real.log 2 - 1) * (N : ℝ) * ξ / 8) := by
  classical
  let t := Real.log 2 * ((N : ℝ) * ξ / 2)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heq : (Finset.univ.filter (fun w : J → X =>
      (N : ℝ) * ξ / 2 ≤ (∑ i, f (w i)))) =
      Finset.univ.filter (fun w : J → X => t ≤ (∑ i, Real.log 2 * f (w i))) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Finset.mul_sum, mul_le_mul_left hlog]
  rw [heq]
  refine (profile_upper_tail (J := J) Q f t hf h₁).trans ?_
  apply Real.exp_le_exp.mpr
  dsimp [t]
  have hN' : (Fintype.card J : ℝ) ≤ N := by exact_mod_cast hN
  have hm := mul_le_mul hN' hmean (Q.E_nonneg hf) (by positivity : (0:ℝ) ≤ N)
  nlinarith

end CenterCount
#print axioms CenterCount.pair_table_normalized_bad
#print axioms CenterCount.profile_table_normalized_bad

-- Source: CenterTableFubini

namespace CenterCount
open CriticalEntropy FiniteLaw

/-- Revealing prescribed coordinates of an independent sample: a uniform
bound on the expectation over unrevealed coordinates passes to the full
table. Used with the bad-event indicator for a fixed signed test set. -/
theorem table_fubini_bound
    {J X : Type*} [Fintype J] [Fintype X] [DecidableEq J]
    (Q : FiniteLaw X) (L : Finset J) (f : (J → X) → ℝ) (a : ℝ)
    (h : ∀ revealed : {j : J // j ∈ L} → X,
      (pi (κ := {j : J // j ∉ L}) (fun _ => Q)).E
        (fun hidden => f (Sum.elim revealed hidden ∘
          (Equiv.sumCompl (fun j : J => j ∈ L)).symm)) ≤ a) :
    (pi (κ := J) (fun _ => Q)).E f ≤ a := by
  rw [pi_E_reindex Q (Equiv.sumCompl (fun j : J => j ∈ L)) f, pi_E_sum_split]
  rw [← (pi (κ := {j : J // j ∈ L}) (fun _ => Q)).E_const a]
  exact FiniteLaw.E_mono _ h

end CenterCount
#print axioms CenterCount.table_fubini_bound

-- Source: CenterHiddenTail

open scoped BigOperators
namespace CenterCount
open CriticalEntropy FiniteLaw

open scoped Classical in
/-- Bound the bad profile event after revealing a fixed subset of table
slots. The entire profile may depend arbitrarily on the revealed entries.
The hidden coordinates remain independent, and no estimate is needed
for revealed assignments where the hereditary mass threshold fails. -/
theorem profile_bad_after_reveal
    {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (Q : FiniteLaw X) (L : Finset J) (N : ℕ) (ξ : ℝ)
    (hN : Fintype.card {j : J // j ∉ L} ≤ N) (hξ : 0 ≤ ξ)
    (goodReveal : ({j : J // j ∈ L} → X) → Prop)
    (W : ({j : J // j ∈ L} → X) → X → ℝ)
    (hf : ∀ a, goodReveal a → ∀ i, 0 ≤ W a i)
    (h₁ : ∀ a, goodReveal a → ∀ i, W a i ≤ 1)
    (hmean : ∀ a, goodReveal a → Q.E (W a) ≤ ξ/8) :
    let bad := fun w : J → X =>
      let a := fun j : {j : J // j ∈ L} => w j.val
      goodReveal a ∧ (N : ℝ)*ξ/2 ≤ ∑ j : {j : J // j ∉ L}, W a (w j.val)
    (pi (κ := J) (fun _ => Q)).E (fun w => if bad w then (1 : ℝ) else 0) ≤
      Real.exp (-(4*Real.log 2-1)*(N : ℝ)*ξ/8) := by
  classical
  dsimp
  apply table_fubini_bound
  intro reveal
  by_cases hreveal : goodReveal reveal
  · have htail := profile_table_normalized_bad (J := {j : J // j ∉ L})
      Q (W reveal) N ξ (hf reveal hreveal) (h₁ reveal hreveal) hN hξ (hmean reveal hreveal)
    rw [← FiniteLaw.mass_indicator] at htail
    apply le_trans ?_ htail
    apply FiniteLaw.E_mono
    intro hidden
    have hl (i : {j : J // j ∈ L}) :
        (Sum.elim reveal hidden ∘ (Equiv.sumCompl (fun j : J => j ∈ L)).symm) i.val = reveal i := by
      change Sum.elim reveal hidden ((Equiv.sumCompl (fun j : J => j ∈ L)).symm i.val) = reveal i
      rw [show (Equiv.sumCompl (fun j : J => j ∈ L)).symm i.val = Sum.inl i from
        (Equiv.symm_apply_eq _).mpr rfl]
      rfl
    have hr (i : {j : J // j ∉ L}) :
        (Sum.elim reveal hidden ∘ (Equiv.sumCompl (fun j : J => j ∈ L)).symm) i.val = hidden i := by
      change Sum.elim reveal hidden ((Equiv.sumCompl (fun j : J => j ∈ L)).symm i.val) = hidden i
      rw [show (Equiv.sumCompl (fun j : J => j ∈ L)).symm i.val = Sum.inr i from
        (Equiv.symm_apply_eq _).mpr rfl]
      rfl
    simp only [hl,hr,hreveal,true_and,Finset.mem_filter,Finset.mem_univ]
    exact le_rfl
  · have hl (hidden : {j : J // j ∉ L} → X) :
        (fun i : {j : J // j ∈ L} => (Sum.elim reveal hidden ∘
          (Equiv.sumCompl (fun j : J => j ∈ L)).symm) i.val) = reveal := by
      funext i
      change Sum.elim reveal hidden ((Equiv.sumCompl (fun j : J => j ∈ L)).symm i.val) = reveal i
      rw [show (Equiv.sumCompl (fun j : J => j ∈ L)).symm i.val = Sum.inl i from
        (Equiv.symm_apply_eq _).mpr rfl]
      rfl
    simp only [hl,hreveal,false_and,if_false,FiniteLaw.E_const]
    positivity

end CenterCount
#print axioms CenterCount.profile_bad_after_reveal

namespace CenterCount
open CriticalEntropy FiniteLaw

open scoped Classical in
/-- Actual whole-table bad-profile bound from the cap on already revealed
slots. No independence of the random error profile itself is assumed. -/
theorem bad_whole_profile_bound
    {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (Q : FiniteLaw X) (L : Finset J) (ξ : ℝ) (hξ : 0 ≤ ξ)
    (goodReveal : ({j : J // j ∈ L} → X) → Prop)
    (W : ({j : J // j ∈ L} → X) → X → ℝ)
    (hf : ∀ a, goodReveal a → ∀ i, 0 ≤ W a i)
    (h₁ : ∀ a, goodReveal a → ∀ i, W a i ≤ 1)
    (hmean : ∀ a, goodReveal a → Q.E (W a) ≤ ξ/8)
    (hknown : ∀ w : J → X, let a := fun i : {j : J // j ∈ L} => w i.val
      goodReveal a → (∑ i ∈ L, W a (w i)) ≤ (Fintype.card J : ℝ)*ξ/2) :
    let bad := fun w : J → X =>
      let a := fun i : {j : J // j ∈ L} => w i.val
      goodReveal a ∧ (Fintype.card J : ℝ)*ξ < ∑ i, W a (w i)
    (pi (κ := J) (fun _ => Q)).mass (Finset.univ.filter bad) ≤
      Real.exp (-(4*Real.log 2-1)*(Fintype.card J : ℝ)*ξ/8) := by
  classical
  dsimp only
  have hN : Fintype.card {j : J // j ∉ L} ≤ Fintype.card J :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hh := profile_bad_after_reveal Q L (Fintype.card J) ξ hN hξ goodReveal W hf h₁ hmean
  rw [← FiniteLaw.mass_indicator]
  refine le_trans ?_ hh
  apply FiniteLaw.E_mono
  intro w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  let a := fun i : {j : J // j ∈ L} => w i.val
  by_cases hbad : goodReveal a ∧ (Fintype.card J : ℝ)*ξ < ∑ i, W a (w i)
  · rw [if_pos hbad]
    have hknown' := hknown w hbad.1
    have hsum : (∑ j : {j : J // j ∉ L}, W a (w j.val)) +
        (∑ j ∈ L, W a (w j)) = ∑ j, W a (w j) := by
      rw [← Finset.sum_subtype (Finset.univ \ L)
        (by simp : ∀ j, j ∈ Finset.univ \ L ↔ j ∉ L) (fun j => W a (w j))]
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset (Finset.subset_univ L)]
    have hb : ((Fintype.card J:ℝ)*ξ/2) ≤ ∑ j : {j : J // j ∉ L}, W a (w j.val) :=
      by linarith [hbad.2]
    rw [if_pos ⟨hbad.1,hb⟩]
  · rw [if_neg hbad]
    split <;> norm_num

end CenterCount
#print axioms CenterCount.bad_whole_profile_bound

-- Source: CenterSamplePairs

open scoped BigOperators
namespace CenterCount
open CriticalEntropy FiniteLaw

open scoped Classical in
theorem pair_table_bad_mass
    {m N B : ℕ} (hm : 0 < m) (hN : 0 < N) (hB : 0 < B)
    (c c' : Fin m → Fin B) {σ : ℝ}
    (hsep : σ <
      (∑ i, (centerVal c i - centerVal c' i)^2) / (m : ℝ)) :
    let Q : FiniteLaw (Fin m) := uniform (by simpa using hm)
    (pi (κ := Fin N) (fun _ => Q)).mass (Finset.univ.filter
      (fun table : Fin N → Fin m =>
        (∑ i, (centerVal c (table i) - centerVal c' (table i))^2) / (N : ℝ) ≤ σ/2)) ≤
    Real.exp (-(1-Real.log 2)*(N : ℝ)*(σ/(B : ℝ)^2)/2) := by
  classical
  dsimp only
  let f (i : Fin m) := (centerVal c i - centerVal c' i)^2 / (B : ℝ)^2
  have hBp : (0 : ℝ) < B := by exact_mod_cast hB
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  have hzero (i) : 0 ≤ f i := by dsimp [f]; positivity
  have hunit (i) : f i ≤ 1 := by
    dsimp [f]
    apply (div_le_iff₀ (sq_pos_of_pos hBp)).mpr
    simp only [one_mul]
    have hc : ((c i).val : ℝ) ≤ B := by exact_mod_cast (c i).isLt.le
    have hc' : ((c' i).val : ℝ) ≤ B := by exact_mod_cast (c' i).isLt.le
    have hz : (0 : ℝ) ≤ (c i).val := by positivity
    have hz' : (0 : ℝ) ≤ (c' i).val := by positivity
    have hh : |centerVal c i - centerVal c' i| ≤ (B : ℝ) := by
      apply abs_le.mpr
      exact ⟨by unfold centerVal; linarith, by unfold centerVal; linarith⟩
    have h := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rwa [sq_abs] at h
  have hmean : σ/(B : ℝ)^2 ≤ (uniform (by simpa using hm)).E f := by
    rw [uniform_E, Fintype.card_fin]
    unfold f
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    have h := mul_le_mul_of_nonneg_right hsep.le (show 0 ≤ ((B : ℝ)^2)⁻¹ by positivity)
    rw [div_eq_mul_inv] at h
    convert h using 1 <;> ring
  have hb := pair_table_normalized_bad (J := Fin N) (uniform (by simpa using hm))
    f (σ/(B : ℝ)^2) hzero hunit hmean
  rw [Fintype.card_fin N] at hb
  convert hb using 2
  ext table
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold f
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  constructor <;> intro h
  · have h₁ := (div_le_iff₀ hNp).mp (by simpa only [div_eq_mul_inv] using h)
    have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ ((B : ℝ)^2)⁻¹ by positivity)
    convert h₂ using 1 <;> ring
  · have h₁ : (∑ i, (centerVal c (table i) - centerVal c' (table i))^2) ≤ (σ * 2⁻¹) * (N : ℝ) := by
      apply (mul_le_mul_right (show 0 < ((B : ℝ)^2)⁻¹ by positivity)).mp
      calc
        _ ≤ (N : ℝ) * (σ * ((B : ℝ)^2)⁻¹) * 2⁻¹ := h
        _ = _ := by ring
    simpa only [div_eq_mul_inv] using (div_le_iff₀ hNp).mpr h₁

end CenterCount
#print axioms CenterCount.pair_table_bad_mass

-- Source: CenterTableUnion

open scoped BigOperators
namespace CenterCount
open CriticalEntropy FiniteLaw

theorem exists_good_table_of_union_bound {T E : Type*} [Fintype T] [Fintype E]
    [DecidableEq T] (P : FiniteLaw T) (bad : E → Finset T)
    (hsum : (∑ j, P.mass (bad j)) < 1) :
    ∃ t : T, ∀ j, t ∉ bad j := by
  classical
  by_contra! H
  have heq : Finset.univ.biUnion bad = (Finset.univ : Finset T) := by
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact H t
  have h₁ := P.union_mass_le bad
  rw [heq, show P.mass (Finset.univ : Finset T) = 1 from P.w_sum] at h₁
  exact (not_lt_of_ge h₁) hsum

/-- Separate pair and error-profile families fit in the same finite
union bound without assuming any independence among bad events. -/
theorem exists_good_table_of_two_union_bounds
    {T A B : Type*} [Fintype T] [Fintype A] [Fintype B] [DecidableEq T]
    (P : FiniteLaw T) (badPair : A → Finset T) (badProfile : B → Finset T)
    (p q : ℝ) (hp : ∀ j, P.mass (badPair j) ≤ p)
    (hq : ∀ j, P.mass (badProfile j) ≤ q)
    (h : (Fintype.card A : ℝ)*p + (Fintype.card B : ℝ)*q < 1) :
    ∃ t : T, (∀ j, t ∉ badPair j) ∧ (∀ j, t ∉ badProfile j) := by
  classical
  let bad : A ⊕ B → Finset T := Sum.elim badPair badProfile
  have hs : (∑ j, P.mass (bad j)) < 1 := by
    rw [Fintype.sum_sum_type]
    have ha : (∑ j, P.mass (badPair j)) ≤ (Fintype.card A : ℝ)*p := by
      calc
        _ ≤ ∑ _j : A, p := Finset.sum_le_sum (fun j _ => hp j)
        _ = _ := by simp
    have hb : (∑ j, P.mass (badProfile j)) ≤ (Fintype.card B : ℝ)*q := by
      calc
        _ ≤ ∑ _j : B, q := Finset.sum_le_sum (fun j _ => hq j)
        _ = _ := by simp
    exact (add_le_add ha hb).trans_lt h
  obtain ⟨t, ht⟩ := exists_good_table_of_union_bound P bad hs
  exact ⟨t, fun j => ht (Sum.inl j), fun j => ht (Sum.inr j)⟩

end CenterCount
#print axioms CenterCount.exists_good_table_of_union_bound
#print axioms CenterCount.exists_good_table_of_two_union_bounds

-- Source: CenterSampledTable

open scoped BigOperators
namespace CenterCount
open CriticalEntropy FiniteLaw

open scoped Classical in
noncomputable def badPairTables {I : Type*} {m N B : ℕ}
    (c : I → Fin m → Fin B) (σ : ℝ) (ij : I × I) : Finset (Fin N → Fin m) :=
  Finset.univ.filter (fun table => ij.1 ≠ ij.2 ∧
    (∑ t, (centerVal (c ij.1) (table t) - centerVal (c ij.2) (table t))^2)/(N : ℝ) ≤ σ/2)

noncomputable def badErrorTables {Row I : Type*} [Fintype Row] {m N B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row)
    (e : I → Finset Row → Fin m → ℝ) (k : ℕ) (δ σ : ℝ)
    (iS : I × {S : Finset (Test N B × Bool) // S.card ≤ 2*k}) : Finset (Fin N → Fin m) :=
  Finset.univ.filter (fun table =>
    let E := signedEvent (fun r => x r ∘ table) iS.2.val
    ((8 : ℝ)^(2*k))⁻¹ ≤ weightMass (P iS.1) E ∧
    δ*σ < (∑ t, (e iS.1 E (table t))^2)/(N : ℝ))

/-- The union bound concludes the actual two properties of an accepted
table, once the two families' individual bounds are established. -/
theorem good_table_of_bad_bounds {Row I : Type*} [Fintype Row] [Fintype I]
    {m N B : ℕ} (x : Row → Fin m → ℕ) (c : I → Fin m → Fin B)
    (P : I → FiniteLaw Row) (e : I → Finset Row → Fin m → ℝ)
    (Q : FiniteLaw (Fin N → Fin m)) (k : ℕ) (δ σ p q : ℝ)
    (hp : ∀ i : I × I, Q.mass (badPairTables (N := N) c σ i) ≤ p)
    (hq : ∀ i : I × {S : Finset (Test N B × Bool) // S.card ≤ 2*k},
      Q.mass (badErrorTables x P e k δ σ i) ≤ q)
    (hbudget : (Fintype.card (I × I) : ℝ)*p +
      (Fintype.card (I × {S : Finset (Test N B × Bool) // S.card ≤ 2*k}) : ℝ)*q < 1) :
    ∃ table : Fin N → Fin m, IsGoodTable table x c P e k δ σ := by
  classical
  obtain ⟨t,hpair,hprofile⟩ := exists_good_table_of_two_union_bounds Q
    (badPairTables (N := N) c σ) (badErrorTables x P e k δ σ) p q hp hq hbudget
  refine ⟨t,?_⟩
  constructor
  · intro i j hij
    have hh := hpair (i,j)
    simpa [badPairTables, hij, not_le] using hh
  · intro i S hS
    dsimp
    intro hmass
    have hh := hprofile (i,⟨S,hS⟩)
    simpa [badErrorTables, hmass, not_lt] using hh

end CenterCount
#print axioms CenterCount.good_table_of_bad_bounds

-- Source: CenterSampleProfiles

open scoped BigOperators
namespace CenterCount
open CriticalEntropy FiniteLaw

open scoped Classical in
theorem actual_profile_bad_mass
    {Row : Type*} [Fintype Row] {m N B k : ℕ}
    (x : Row → Fin m → ℕ) (P : FiniteLaw Row)
    (e : Finset Row → Fin m → ℝ)
    (hm : 0 < m) (hN : 0 < N) (hB : 1 ≤ B)
    (C τ σ δ : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ 1) (hτσ : τ ≤ σ) (hδ : 0 < δ)
    (hC : 400/(Real.exp 1^4*δ) ≤ C)
    (hLen : C * (Real.exp 1 * B / τ)^4*k ≤ (N : ℝ))
    (S : Finset (Test N B × Bool)) (hS : S.card ≤ 2*k)
    (he : ∀ T : Finset (Test m B × Bool),
      let E := signedEvent x T
      ((8 : ℝ)^(2*k))⁻¹ ≤ weightMass P E →
        (∀ i, 0 ≤ e E i ∧ e E i ≤ 10 * (B : ℝ)) ∧
          (∑ i, (e E i)^2) / (m : ℝ) ≤ δ/8*σ) :
    let Q : FiniteLaw (Fin m) := uniform (by simpa using hm)
    (pi (κ := Fin N) (fun _ => Q)).mass
      (badErrorTables x (fun _ : Unit => P) (fun _ : Unit => e) k δ σ ((),⟨S,hS⟩)) ≤
          Real.exp (-(4*Real.log 2-1)*(N : ℝ)*(δ*σ/(100*(B : ℝ)^2))/8) := by
  classical
  dsimp only
  let Q : FiniteLaw (Fin m) := uniform (by simpa using hm)
  have hBp : (0 : ℝ) < B := by exact_mod_cast hB
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hbp : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hσ : 0 < σ := hτ.trans_le hτσ
  let K : ℝ := 100*(B : ℝ)^2
  have hK : 0 < K := by dsimp [K]; positivity
  let ξ := δ*σ/K
  have hξ : 0 ≤ ξ := div_nonneg (mul_nonneg hδ.le hσ.le) hK.le
  let L := S.image (fun j => j.1.1)
  have hL : L.card ≤ 2*k := Finset.card_image_le.trans hS
  let extend (a : {j : Fin N // j ∈ L} → Fin m) (j : Fin N) :=
    if hj : j ∈ L then a ⟨j,hj⟩ else ⟨0,hm⟩
  let tests (a : {j : Fin N // j ∈ L} → Fin m) := S.image (signedTestToAmbient (extend a))
  let Event (a : {j : Fin N // j ∈ L} → Fin m) := signedEvent x (tests a)
  let Good (a : {j : Fin N // j ∈ L} → Fin m) := ((8 : ℝ)^(2*k))⁻¹ ≤ weightMass P (Event a)
  let W (a : {j : Fin N // j ∈ L} → Fin m) (i : Fin m) := (e (Event a) i)^2 / K
  have hE (w : Fin N → Fin m) :
      Event (fun i : {j : Fin N // j ∈ L} => w i.val) =
        signedEvent (fun r => x r ∘ w) S := by
    rw [table_event_projection]
    unfold Event tests
    congr 1
    apply table_event_projects_using_only_queried_slots
    intro j hj
    have hmem : j.1.1 ∈ L := Finset.mem_image_of_mem _ hj
    simp [extend,hmem]
  have hz (a : {j : Fin N // j ∈ L} → Fin m) (ha : Good a) (i : Fin m) : 0 ≤ W a i :=
    div_nonneg (sq_nonneg _) hK.le
  have hu (a : {j : Fin N // j ∈ L} → Fin m) (ha : Good a) (i : Fin m) : W a i ≤ 1 := by
    apply (div_le_iff₀ hK).mpr
    rw [one_mul, show K = (10*(B : ℝ))^2 by dsimp [K]; ring]
    have hi := (he (tests a) ha).1 i
    exact pow_le_pow_left₀ hi.1 hi.2 2
  have havg (a : {j : Fin N // j ∈ L} → Fin m) (ha : Good a) : Q.E (W a) ≤ ξ/8 := by
    have hh := (he (tests a) ha).2
    unfold Q W ξ
    rw [uniform_E, Fintype.card_fin]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    have hp := mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr hK.le)
    rw [div_eq_mul_inv] at hp
    convert hp using 1 <;> ring
  have hknown (w : Fin N → Fin m) : let a := fun i : {j : Fin N // j ∈ L} => w i.val
      Good a → (∑ i ∈ L, W a (w i)) ≤ (N : ℝ)*ξ/2 := by
    dsimp only
    let a := fun i : {j : Fin N // j ∈ L} => w i.val
    intro ha
    have hh := revealed_energy_bound L (fun j => e (Event a) (w j))
      hBp.le (show (L.card : ℝ) ≤ 2*(k : ℝ) by exact_mod_cast hL) (fun j _ => (he (tests a) ha).1 (w j))
    have hbudget := sampled_reveal_budget hNp (by positivity : (0 : ℝ) ≤ k)
      hbp hτ hτ' hτσ hδ hC hLen
    have hRaw : (∑ i ∈ L, (e (Event a) (w i))^2) ≤ (δ*σ/2)*(N : ℝ) :=
      hh.trans ((div_le_iff₀ hNp).mp hbudget)
    change (∑ i ∈ L, W a (w i)) ≤ _
    unfold W ξ
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right hRaw (inv_nonneg.mpr hK.le)).trans_eq (by ring)
  have ht := bad_whole_profile_bound Q L ξ hξ Good W hz hu havg
    (by simpa only [Fintype.card_fin] using hknown)
  simp only [Fintype.card_fin N] at ht
  refine le_trans ?_ ht
  apply mass_mono (pi (κ := Fin N) (fun _ => Q))
  intro w hw
  simp only [badErrorTables, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  let a := fun i : {j : Fin N // j ∈ L} => w i.val
  have hE' := hE w
  change Good a ∧ (N : ℝ)*ξ < ∑ j, W a (w j)
  refine ⟨by unfold Good; rw [hE']; exact hw.1,?_⟩
  have hw' := hw.2
  change δ*σ < (∑ j, (e (signedEvent (fun r => x r ∘ w) S) (w j))^2) / (N:ℝ) at hw'
  unfold W ξ
  rw [hE']
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have hraw := (lt_div_iff₀ hNp).mp hw'
  exact (by simpa [mul_assoc,mul_left_comm,mul_comm] using
    mul_lt_mul_of_pos_right hraw (inv_pos.mpr hK))

end CenterCount
#print axioms CenterCount.actual_profile_bad_mass

-- Source: CenterTestFamilyCount

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

theorem signed_test_count (N B : ℕ) :
    Fintype.card (Test N B × Bool) ≤ 2*N*B := by
  have h : Fintype.card {t : Fin B // 0 < t.val} ≤ B := by
    simpa using Fintype.card_subtype_le (fun t : Fin B => 0 < t.val)
  simp only [Test, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left N h)).trans_eq (by ring)

theorem short_family_card {A : Type*} [Fintype A] (ℓ : ℕ) :
    Fintype.card {S : Finset A // S.card ≤ ℓ} =
      ∑ j ∈ Finset.Iic ℓ, (Fintype.card A).choose j := by
  classical
  rw [Fintype.card_subtype]
  let Q : Finset (Finset A) := Finset.univ.filter (fun S => S.card ≤ ℓ)
  change Q.card = _
  have hmap : ∀ S ∈ Q, S.card ∈ Finset.Iic ℓ := by
    intro S hS
    exact Finset.mem_Iic.mpr (Finset.mem_filter.mp hS).2
  have hQ : Q.card = ∑ _S ∈ Q, (1 : ℕ) := by simp
  rw [hQ, ← Finset.sum_fiberwise_of_maps_to' hmap (fun _ => (1 : ℕ))]
  apply Finset.sum_congr rfl
  intro j hj
  have hEq : Q.filter (fun S => S.card = j) =
      (Finset.univ : Finset A).powersetCard j := by
    ext S
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ Finset.mem_Iic.mp hj,h⟩⟩
  rw [hEq]
  simp

theorem table_profile_family_count {I : Type*} [Fintype I] (N B k : ℕ)
    (hk : 0 < k) (hsize : 2*k ≤ 2*N*B) :
    (Fintype.card (I × {S : Finset (Test N B × Bool) // S.card ≤ 2*k}) : ℝ) ≤
      (Fintype.card I : ℝ) * (Real.exp 1 * (2*N*B : ℕ) / (2*k : ℕ))^(2*k) := by
  rw [Fintype.card_prod, Nat.cast_mul, short_family_card]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hs : (∑ j ∈ Finset.Iic (2*k), ((Fintype.card (Test N B × Bool)).choose j : ℝ)) ≤
      ∑ j ∈ Finset.Iic (2*k), ((2*N*B).choose j : ℝ) := by
    apply Finset.sum_le_sum
    intro j _
    exact_mod_cast Nat.choose_le_choose j (signed_test_count N B)
  push_cast
  simpa using hs.trans (choose_sum_exp_bound (show 0 < 2*k by omega) hsize)

end CenterCount
#print axioms CenterCount.signed_test_count
#print axioms CenterCount.short_family_card
#print axioms CenterCount.table_profile_family_count

-- Source: CenterUnionConstants

namespace CenterCount

/-- A single absolute sampling constant makes both finite union-bound
families small, once the common exponential rate is chosen. This statement
explicitly absorbs the logarithm of the table constant itself. -/
theorem choose_table_constant {c : ℝ} (hc : 0 < c) (Cmin : ℝ) :
    ∃ C : ℝ, max 1 Cmin ≤ C ∧ ∀ u k : ℝ, 1 ≤ u → 1 ≤ k →
      Real.exp (k * (3 + 2 * Real.log (2*C) + 10 * Real.log u - c*C*u^2)) ≤ 1/4 := by
  obtain ⟨C,hC,hCp,hbig⟩ := choose_K0_last hc (by norm_num : (0:ℝ) < 20) (max 1 Cmin)
  have hC₁ : 1 ≤ C := (le_max_left _ _).trans hC
  refine ⟨C,hC,?_⟩
  intro u k hu hk
  have hup : 0 < u := by linarith
  have hu₂ : 1 ≤ u^2 := by nlinarith
  have hlogU : Real.log u ≤ u^2 := by
    have h := Real.log_le_sub_one_of_pos hup
    nlinarith
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC₁
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlarge := hbig 1 (by norm_num)
  simp only [mul_one] at hlarge
  have hm := mul_lt_mul_of_pos_right hlarge (show 0 < u^2 by positivity)
  have hm' := mul_le_mul_of_nonneg_right hu₂ (show 0 ≤ Real.log C by positivity)
  have hsum : 3 + 2 * Real.log (2*C) + 10 * Real.log u - c*C*u^2 ≤ -2 := by
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hCp.ne']
    nlinarith [hm,hm']
  have hsum' : k * (3 + 2 * Real.log (2*C) + 10 * Real.log u - c*C*u^2) ≤ -2 := by
    have hprod := mul_le_mul_of_nonneg_left hsum (show 0 ≤ k by linarith)
    linarith
  have hlog4 : Real.log 4 ≤ 2 := by rw [show (4:ℝ)=2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; linarith
  rw [show (1/4:ℝ) = Real.exp (-(Real.log 4)) by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 4)]; norm_num]
  exact Real.exp_le_exp.mpr (by linarith)

end CenterCount
#print axioms CenterCount.choose_table_constant

-- Source: CenterTableUnionEstimate

namespace CenterCount

/-- Combine the sizes of the pair family and the signed-short-event
family, at the exact exponential loss of the paper. The shared rate c
can be the smaller rate from the two Chernoff applications. -/
theorem table_union_estimate {c : ℝ} (hc : 0 < c) (Cmin : ℝ) :
    ∃ C : ℝ, max 1 Cmin ≤ C ∧ ∀ (u M N B : ℝ) (k : ℕ),
      1 ≤ u → 1 ≤ k → 0 ≤ M → 0 < N → 0 < B → B ≤ u →
      M ≤ Real.exp k → N ≤ 2*C*u^4*k →
      M^2 * Real.exp (-c*C*u^2*k) +
        M * (Real.exp 1 * N * B / k)^(2*k) * Real.exp (-c*C*u^2*k) ≤ 1/2 := by
  obtain ⟨C, hC, hsmall⟩ := choose_table_constant hc Cmin
  have hC₁ : 1 ≤ C := (le_max_left _ _).trans hC
  refine ⟨C,hC,?_⟩
  intro u M N B k hu hk hM hN hB hBu hMk hNk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := by linarith
  have hu' : 0 < u := by linarith
  have hCp : 0 < C := by linarith
  let A := Real.exp 1 * N * B / (k : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hb : A ≤ Real.exp 1 * (2*C) * u^5 := by
    unfold A
    apply (div_le_iff₀ hkp).mpr
    have h₀ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNk hB.le) (Real.exp_nonneg 1)
    have h₁ := mul_le_mul_of_nonneg_left hBu
      (show 0 ≤ Real.exp 1 * (2*C*u^4*k) by positivity)
    rw [pow_succ]
    nlinarith only [h₀,h₁]
  have hlog := Real.log_le_log hA hb
  rw [Real.log_mul (by positivity : Real.exp 1 * (2*C) ≠ 0) (by positivity : u^5 ≠ 0),
    Real.log_mul (Real.exp_ne_zero 1) (by positivity : 2*C ≠ 0), Real.log_exp, Real.log_pow] at hlog
  have hAexp : A^(2*k) = Real.exp (((2*k : ℕ) : ℝ)*Real.log A) := by
    rw [Real.exp_nat_mul, Real.exp_log hA]
  have hE : Real.exp k * A^(2*k) * Real.exp (-c*C*u^2*k) ≤
      Real.exp ((k : ℝ)*(3+2*Real.log (2*C)+10*Real.log u-c*C*u^2)) := by
    rw [hAexp, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    change Real.log A ≤ 1 + Real.log (2*C) + 5*Real.log u at hlog
    have hh := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2*(k : ℝ) by positivity)
    calc
      _ ≤ (k : ℝ) + 2*k*(1+Real.log (2*C)+5*Real.log u) + -c*C*u^2*k :=
        add_le_add_right (add_le_add_left hh _) _
      _ = _ := by ring
  have hprof : M*A^(2*k)*Real.exp (-c*C*u^2*k) ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMk (by positivity))
      (Real.exp_nonneg _)).trans (hE.trans (hsmall u k hu hk'))
  have hpairs : M^2*Real.exp (-c*C*u^2*k) ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM hMk 2)
      (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine (Real.exp_le_exp.mpr ?_).trans (hsmall u k hu hk')
    have hlogC : 0 ≤ Real.log (2*C) := Real.log_nonneg (by linarith)
    have hlogU : 0 ≤ Real.log u := Real.log_nonneg hu
    norm_num
    nlinarith [mul_nonneg hkp.le hlogC, mul_nonneg hkp.le hlogU]
  change M^2 * _ + M*A^(2*k)*_ ≤ _
  linarith

end CenterCount
#print axioms CenterCount.table_union_estimate

-- Source: CenterSampledTableMain

open scoped BigOperators
namespace CenterCount
open CriticalEntropy FiniteLaw

theorem common_table_rate (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ (1-Real.log 2)/2 ∧ c ≤ δ*(4*Real.log 2-1)/800 := by
  have hl₁ := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≠ 1)
  have hl₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at hl₂
  have hp : 0 < (1-Real.log 2)/2 := by linarith
  have hp' : 0 < δ*(4*Real.log 2-1)/800 := by
    have hl : 0 < 4*Real.log 2-1 := by linarith
    positivity
  exact ⟨_,lt_min hp hp',min_le_left _ _,min_le_right _ _⟩

/-- Sampled coordinate table at the exact dimensional scale of the paper.
The error vectors are fixed on ambient events and may otherwise vary
arbitrarily with that event and with its center index. -/
theorem sampled_coordinate_table (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {Row I : Type} [Fintype Row] [Fintype I]
      {m B k : ℕ}, 0 < m → 2 ≤ B → 1 ≤ k →
      ∀ (τ σ : ℝ), 0 < τ → τ ≤ 1 → τ ≤ σ →
      0 < Fintype.card I → Real.log (Fintype.card I : ℝ) ≤ k →
      ∀ (x : Row → Fin m → ℕ) (c : I → Fin m → Fin B)
        (P : I → FiniteLaw Row) (e : I → Finset Row → Fin m → ℝ),
      (∀ i j, i ≠ j → σ <
        (∑ a, (centerVal (c i) a-centerVal (c j) a)^2) / (m : ℝ)) →
      (∀ (i : I) (T : Finset (Test m B × Bool)),
        let E := signedEvent x T
        ((8 : ℝ)^(2*k))⁻¹ ≤ weightMass (P i) E →
        (∀ a, 0 ≤ e i E a ∧ e i E a ≤ 10*(B : ℝ)) ∧
        (∑ a, (e i E a)^2) / (m : ℝ) ≤ δ/8*σ) →
      let N := ⌈C*(Real.exp 1*B/τ)^4*k⌉₊
      ∃ table : Fin N → Fin m, IsGoodTable table x c P e k δ σ := by
  classical
  obtain ⟨rate,hRate,hpairRate,hprofileRate⟩ := common_table_rate δ hδ
  obtain ⟨C,hC,hbudget⟩ := table_union_estimate hRate (400/(Real.exp 1^4*δ))
  have hC₁ : 1 ≤ C := (le_max_left _ _).trans hC
  have hC₂ : 400/(Real.exp 1^4*δ) ≤ C := (le_max_right _ _).trans hC
  refine ⟨C,hC₁,?_⟩
  intro Row I _ _ m B k hm hB hk τ σ hτ hτ' hτσ hI hMk x c P e hsep he
  let u := Real.exp 1*(B : ℝ)/τ
  let N := ⌈C*u^4*k⌉₊
  obtain ⟨hBu,hu,hNk,hNup,hNlow,hNσ⟩ := sampled_exact_size hC₁
    (show (1 : ℝ) ≤ B by exact_mod_cast (show 1 ≤ B by omega)) hτ hτ' hτσ hk
  change B ≤ u at hBu
  change 1 ≤ u at hu
  change k ≤ N at hNk
  change (N : ℝ) ≤ 2*C*u^4*k at hNup
  change C*u^4*k ≤ (N : ℝ) at hNlow
  change C*u^2*k ≤ (N : ℝ)*σ/(B : ℝ)^2 at hNσ
  have hN : 0 < N := by omega
  have hB₁ : 1 ≤ B := by omega
  have hB₀ : 0 < B := by omega
  have hI' : (0 : ℝ) < Fintype.card I := by exact_mod_cast hI
  have hM : (Fintype.card I : ℝ) ≤ Real.exp k := by
    calc
      _ = Real.exp (Real.log (Fintype.card I : ℝ)) := (Real.exp_log hI').symm
      _ ≤ _ := Real.exp_le_exp.mpr hMk
  let Q : FiniteLaw (Fin m) := uniform (by simpa using hm)
  let QT : FiniteLaw (Fin N → Fin m) := pi (κ := Fin N) (fun _ => Q)
  let prob := Real.exp (-rate*C*u^2*k)
  have hσ : 0 < σ := hτ.trans_le hτσ
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hBp : (0 : ℝ) < B := by exact_mod_cast hB₀
  have hp : ∀ ij : I × I, QT.mass (badPairTables (N := N) c σ ij) ≤ prob := by
    rintro ⟨i,j⟩
    by_cases hij : i = j
    · subst j
      simp [badPairTables,weightMass,FiniteLaw.mass,prob,Real.exp_nonneg]
    · have hpair := pair_table_bad_mass hm hN hB₀ (c i) (c j) (hsep i j hij)
      have hc' : Real.exp (-(1-Real.log 2)*(N : ℝ)*(σ/(B : ℝ)^2)/2) ≤ prob := by
        unfold prob
        apply Real.exp_le_exp.mpr
        have h₁ := mul_le_mul_of_nonneg_left hNσ hRate.le
        have h₂ := mul_le_mul_of_nonneg_right hpairRate
          (show 0 ≤ (N : ℝ)*σ/(B : ℝ)^2 by positivity)
        convert neg_le_neg (h₁.trans h₂) using 1 <;> field_simp [hBp.ne'] <;> ring
      have h := hpair.trans hc'
      simpa [QT,Q,badPairTables,hij] using h
  have hq : ∀ v : I × {S : Finset (Test N B × Bool) // S.card ≤ 2*k},
      QT.mass (badErrorTables x P e k δ σ v) ≤ prob := by
    rintro ⟨i, S, hS⟩
    have hprofile := actual_profile_bad_mass x (P i) (e i) hm hN hB₁ C τ σ δ hτ hτ' hτσ hδ hC₂ hNlow S hS (he i)
    have hc' : Real.exp (-(4*Real.log 2-1)*(N : ℝ)*(δ*σ/(100*(B : ℝ)^2))/8) ≤ prob := by
      unfold prob
      apply Real.exp_le_exp.mpr
      have h₁ := mul_le_mul_of_nonneg_left hNσ hRate.le
      have h₂ := mul_le_mul_of_nonneg_right hprofileRate
          (show 0 ≤ (N : ℝ)*σ/(B : ℝ)^2 by positivity)
      convert neg_le_neg (h₁.trans h₂) using 1 <;> field_simp [hBp.ne'] <;> ring
    simpa [QT,Q,badErrorTables] using hprofile.trans hc'
  have hProfileCard := table_profile_family_count (I := I) N B k (by omega)
    (show 2*k ≤ 2*N*B by
      have hh := Nat.mul_le_mul_left 2 hNk
      exact hh.trans (Nat.le_mul_of_pos_right (2*N) hB₀))
  have hquot : Real.exp 1 * ((2*N*B : ℕ) : ℝ) / ((2*k : ℕ) : ℝ) =
      Real.exp 1 * (N : ℝ) * B / k := by
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    push_cast
    field_simp [hkR]
    <;> ring
  rw [hquot] at hProfileCard
  have hsum := hbudget u (Fintype.card I) N B k hu hk (by positivity) hNp hBp hBu hM hNup
  have hPairCard : (Fintype.card (I × I) : ℝ) = (Fintype.card I : ℝ)^2 := by
    simp [Fintype.card_prod,pow_two]
  have htotal : (Fintype.card (I × I) : ℝ)*prob +
      (Fintype.card (I × {S : Finset (Test N B × Bool) // S.card ≤ 2*k}) : ℝ)*prob < 1 := by
    rw [hPairCard]
    apply lt_of_le_of_lt ?_ (show (1/2 : ℝ) < 1 by norm_num)
    refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_right hProfileCard
      (show 0 ≤ prob by unfold prob; positivity)) _) ?_
    simpa only [prob] using hsum
  exact good_table_of_bad_bounds x c P e QT k δ σ prob prob hp hq htotal

end CenterCount
#print axioms CenterCount.common_table_rate
#print axioms CenterCount.sampled_coordinate_table
