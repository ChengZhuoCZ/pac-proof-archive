import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

namespace AbsolutePAC.Lower

def sign (s : Bool) : ℝ := if s then 1 else -1

def hardValue {J K : Type*} (b w : ℝ) (θ : J → Bool) (s : J × K → Bool)
    (x : J × K) : ℝ := b * sign (θ x.1) + w * sign (s x)

def HardShatters {J K T : Type*} (b w a : ℝ) (x : T → J × K) : Prop :=
  ∃ r : T → ℝ, ∀ σ : T → Bool, ∃ (θ : J → Bool) (s : J × K → Bool),
    ∀ i, a ≤ sign (σ i) * (hardValue b w θ s (x i)-r i)

theorem margin_forces_group_orientation {b w a r : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hwa : w < a) {θp θm sp sm : Bool}
    (hp : a ≤ b * sign θp + w * sign sp - r)
    (hm : a ≤ r - (b * sign θm + w * sign sm)) : θp = true ∧ θm = false := by
  cases θp <;> cases θm <;> cases sp <;> cases sm <;>
    simp [sign] at hp hm ⊢ <;> linarith

theorem hardShatters_group_injective {J K T : Type*} {b w a : ℝ} (x : T → J × K)
    (hb : 0 ≤ b) (hw : 0 ≤ w) (hwa : w < a) (h : HardShatters b w a x) :
    Function.Injective (fun i => (x i).1) := by
  classical
  intro i j hgrp
  by_contra hij
  obtain ⟨r, hr⟩ := h
  let sp : T → Bool := fun k => decide (k = i)
  let sm : T → Bool := fun k => ! sp k
  obtain ⟨θp, s₁, hp⟩ := hr sp
  obtain ⟨θm, s₂, hm⟩ := hr sm
  have hpi := hp i
  have hmi := hm i
  have hpj := hp j
  have hmj := hm j
  have e₁ : sign (sp i) = 1 := by simp [sp, sign]
  have e₂ : sign (sm i) = -1 := by simp [sm,sp, sign]
  have e₃ : sign (sp j) = -1 := by simp [sp, sign, Ne.symm hij]
  have e₄ : sign (sm j) = 1 := by simp [sm,sp, sign, Ne.symm hij]
  simp only [e₁,one_mul,hardValue] at hpi
  simp only [e₂,neg_mul,one_mul,hardValue] at hmi
  simp only [e₃,neg_mul,one_mul,hardValue] at hpj
  simp only [e₄,one_mul,hardValue] at hmj
  have h₁ := margin_forces_group_orientation hb hw hwa hpi (show
    a ≤ r i - (b * sign (θm (x i).1) + w * sign (s₂ (x i))) by linarith)
  have h₂ := margin_forces_group_orientation hb hw hwa hmj (show
    a ≤ r j - (b * sign (θp (x j).1) + w * sign (s₁ (x j))) by linarith)
  have ha := h₁.1
  have hc := h₂.2
  change (x i).1 = (x j).1 at hgrp
  rw [hgrp,hc] at ha
  contradiction

theorem hardShatters_lower {J K : Type*} (k : K) {b w a : ℝ} (h : a ≤ b+w) :
    HardShatters b w a (fun j : J => (j,k)) := by
  refine ⟨fun _ => 0, fun σ => ⟨σ, fun x => σ x.1, ?_⟩⟩
  intro j
  have he : sign (σ j) * (hardValue b w σ (fun x => σ x.1) (j,k) - 0) = b+w := by
    cases hs : σ j <;> simp [hardValue,hs,sign] <;> ring
  change a ≤ sign (σ j) * (hardValue b w σ (fun x => σ x.1) (j,k) - 0)
  rwa [he]

theorem hardShatters_card_upper {J K T : Type*} [Fintype J] [Fintype T]
    {b w a : ℝ} (x : T → J × K) (hb : 0 ≤ b) (hw : 0 ≤ w) (hwa : w < a)
    (h : HardShatters b w a x) :
    Fintype.card T ≤ Fintype.card J :=
  Fintype.card_le_of_injective _ (hardShatters_group_injective x hb hw hwa h)

end AbsolutePAC.Lower

#print axioms AbsolutePAC.Lower.hardShatters_card_upper
#print axioms AbsolutePAC.Lower.hardShatters_lower


namespace AbsolutePAC.Lower

open scoped BigOperators

theorem hardRisk_pointwise {J K : Type*} {b w R u : ℝ}
    (hb : 0 ≤ b) (hw : 0 ≤ w) (hR : b+w = R)
    (hu : u ∈ Set.Icc (-R) R) (θ : J → Bool) (σ : J × K → Bool) (x : J × K) :
    |u - R*sign (σ x)| - |hardValue b w θ σ x - R*sign (σ x)| =
      w + (b*sign (θ x.1)-u)*sign (σ x) := by
  have hL := hu.1
  have hU := hu.2
  cases hs : σ x <;> cases ht : θ x.1 <;>
    simp only [hs,ht,sign,if_true,if_false,Bool.false_eq_true,hardValue,mul_one,mul_neg,neg_neg]
  · rw [abs_of_nonneg (by linarith : 0 ≤ u - -R),
      abs_of_nonneg (by linarith : 0 ≤ -b + -w - -R)]
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ u - -R),
      abs_of_nonneg (by linarith : 0 ≤ b + -w - -R)]
    linarith
  · rw [abs_of_nonpos (by linarith : u-R ≤ 0),
      abs_of_nonpos (by linarith : -b + w - R ≤ 0)]
    linarith
  · rw [abs_of_nonpos (by linarith : u-R ≤ 0),
      abs_of_nonpos (by linarith : b + w - R ≤ 0)]
    linarith

end AbsolutePAC.Lower

#print axioms AbsolutePAC.Lower.hardRisk_pointwise
