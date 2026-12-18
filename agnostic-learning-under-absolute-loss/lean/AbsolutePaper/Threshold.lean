import AbsolutePaper.AbsolutePAC
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AbsolutePAC.Threshold

open Set MeasureTheory

noncomputable def cut (a u t : ℝ) : Option Bool :=
  if t + a ≤ u then some true else if u ≤ t - a then some false else none

def matchSet (s : Bool) (a u : ℝ) : Set ℝ :=
  if s then Iic (u-a) else Ici (u+a)

noncomputable def score (s : Bool) (a u t : ℝ) : ℝ :=
  if cut a u t = some s then 1 else -1

def sign (s : Bool) : ℝ := if s then 1 else -1

theorem matchSet_measurable (s : Bool) (a u : ℝ) : MeasurableSet (matchSet s a u) := by
  cases s <;> simp [matchSet, measurableSet_Iic, measurableSet_Ici]

theorem score_eq (s : Bool) {a : ℝ} (ha : 0 < a) (u t : ℝ) :
    score s a u t = (matchSet s a u).indicator (fun _ => (2 : ℝ)) t - 1 := by
  have hp : t + a ≤ u ↔ t ≤ u-a := by constructor <;> intro h <;> linarith
  have hm : u ≤ t-a ↔ u+a ≤ t := by constructor <;> intro h <;> linarith
  by_cases h₁ : t + a ≤ u
  · have h₂ : ¬ u ≤ t-a := by linarith
    cases s <;> simp [score, cut, matchSet, h₁, h₂, hp.mp h₁, not_congr hm |>.mp h₂] <;> norm_num
  · by_cases h₂ : u ≤ t-a
    · cases s <;> simp [score, cut, matchSet, h₁, h₂, (not_congr hp).mp h₁, hm.mp h₂] <;> norm_num
    · cases s <;> simp [score, cut, matchSet, h₁, h₂, (not_congr hp).mp h₁, (not_congr hm).mp h₂]

theorem matchSet_inter_measure (s : Bool) {R a u : ℝ} (ha : 0 < a)
    (hu : u ∈ Icc (-R) R) :
    volume.real (matchSet s a u ∩ Icc (-R+a) (R-a)) =
      max (R + sign s * u - 2*a) 0 := by
  have hL := hu.1
  have hU := hu.2
  cases s
  · have he : Ici (u+a) ∩ Icc (-R+a) (R-a) = Icc (u+a) (R-a) := by
      ext t
      simp only [mem_inter_iff, mem_Ici, mem_Icc]
      constructor <;> rintro ⟨h₁,h₂⟩
      · exact ⟨h₁,h₂.2⟩
      · exact ⟨h₁,by linarith,h₂⟩
    simp only [matchSet, Bool.false_eq_true, if_false, he, Real.volume_real_Icc, sign,
      neg_mul, one_mul]
    congr 1 <;> ring
  · have he : Iic (u-a) ∩ Icc (-R+a) (R-a) = Icc (-R+a) (u-a) := by
      ext t
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor <;> rintro ⟨h₁,h₂⟩
      · exact ⟨h₂.1,h₁⟩
      · exact ⟨h₂,h₁,by linarith⟩
    simp only [matchSet, if_true, he, Real.volume_real_Icc, sign, one_mul]
    congr 1 <;> ring

theorem threshold_integration (s : Bool) {R a u : ℝ} (ha : 0 < a) (haR : a ≤ R)
    (hu : u ∈ Icc (-R) R) :
    a + (∫ t in Icc (-R+a) (R-a), score s a u t) / 2 =
      max (sign s * u) (2*a-R) := by
  let S := Icc (-R+a) (R-a)
  let B := matchSet s a u
  let ν := volume.restrict S
  have hB : MeasurableSet B := matchSet_measurable s a u
  have hfin : IsFiniteMeasure ν := by
    dsimp [ν,S]
    infer_instance
  letI : IsFiniteMeasure ν := hfin
  change a + (∫ t, score s a u t ∂ν) / 2 = _
  simp_rw [score_eq s ha u]
  rw [integral_sub ((integrable_const (2 : ℝ)).indicator hB) (integrable_const 1)]
  rw [integral_indicator_const _ hB, integral_const]
  have hb : ν.real B = max (R + sign s * u - 2*a) 0 := by
    exact (measureReal_restrict_apply hB).trans (matchSet_inter_measure s ha hu)
  have hs : ν.real univ = R-a-(-R+a) := by
    change (volume.restrict S).real univ = _
    rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter]
    apply Real.volume_real_Icc_of_le
    linarith
  rw [hb, hs]
  simp only [smul_eq_mul]
  rcases le_total (sign s * u) (2*a-R) with h | h
  · rw [max_eq_right (show R + sign s*u - 2*a ≤ 0 by linarith), max_eq_right h]
    ring
  · rw [max_eq_left (show 0 ≤ R + sign s*u - 2*a by linarith), max_eq_left h]
    ring

end AbsolutePAC.Threshold

#print axioms AbsolutePAC.Threshold.threshold_integration

namespace AbsolutePAC.Threshold

open Set

variable {I X F : Type*} [DecidableEq I]

def PartialShatters (H : Set (I → Option Bool)) (J : Finset I) : Prop :=
  ∀ σ : {i // i ∈ J} → Bool, ∃ h ∈ H, ∀ i : {i // i ∈ J}, h i = some (σ i)

def FatShatters (f : F → X → ℝ) (x : I → X) (J : Finset I) (a : ℝ) : Prop :=
  Set.InjOn x (J : Set I) ∧ ∃ r : I → ℝ,
  ∀ σ : {i // i ∈ J} → Bool, ∃ θ : F, ∀ i : {i // i ∈ J},
    a ≤ sign (σ i) * (f θ (x i) - r i)

def thresholdClass (f : F → X → ℝ) (x : I → X) (a t : ℝ) : Set (I → Option Bool) :=
  Set.range fun θ => fun i => cut a (f θ (x i)) t

theorem partialShatters_to_fatShatters (f : F → X → ℝ) (x : I → X)
    (J : Finset I) {a t : ℝ} (ha : 0 < a)
    (hs : PartialShatters (thresholdClass f x a t) J) :
    FatShatters f x J a := by
  constructor
  · intro i hi j hj hx
    by_contra hne
    let σ : {i // i ∈ J} → Bool := fun k => decide (k.val = i)
    obtain ⟨g, ⟨θ, rfl⟩, hg⟩ := hs σ
    have h₁ := hg ⟨i,hi⟩
    have h₂ := hg ⟨j,hj⟩
    simp [σ, Ne.symm hne] at h₁ h₂
    rw [hx,h₂] at h₁
    contradiction
  · refine ⟨fun _ => t, ?_⟩
    intro σ
    obtain ⟨g, ⟨θ,rfl⟩, hg⟩ := hs σ
    refine ⟨θ, ?_⟩
    intro i
    have h := hg i
    change cut a (f θ (x i)) t = some (σ i) at h
    cases hb : σ i
    · have hminus : f θ (x i) ≤ t-a := by
        unfold cut at h
        split at h
        · simp [hb] at h
        · split at h <;> simp_all
      simp only [sign, Bool.false_eq_true, if_false, neg_mul, one_mul]
      linarith
    · have hplus : t+a ≤ f θ (x i) := by
        unfold cut at h
        split at h
        · assumption
        · split at h <;> simp_all
      simp only [sign, if_true, one_mul]
      linarith

end AbsolutePAC.Threshold

#print axioms AbsolutePAC.Threshold.partialShatters_to_fatShatters

namespace AbsolutePAC.Threshold

open scoped BigOperators
variable {I : Type*} [DecidableEq I] [Fintype I]

noncomputable def partialScore (s : Bool) (h : Option Bool) : ℝ :=
  if h = some s then 1 else -1

noncomputable def preferred (H : Set (I → Option Bool)) (i : I) : Bool := by
  classical
  exact if ∃ h ∈ H, h i = some true then true else false

theorem singleton_shatters (H : Set (I → Option Bool)) (i : I)
    (hp : ∃ h ∈ H, h i = some true) (hm : ∃ h ∈ H, h i = some false) :
    PartialShatters H {i} := by
  intro σ
  let j : {k // k ∈ ({i} : Finset I)} := ⟨i,Finset.mem_singleton_self _⟩
  have he (k : {k // k ∈ ({i} : Finset I)}) : k = j :=
    Subtype.ext (Finset.mem_singleton.mp k.property)
  cases hs : σ j
  · obtain ⟨h,hH,hh⟩ := hm
    exact ⟨h,hH,fun k => by rw [he k,hs]; exact hh⟩
  · obtain ⟨h,hH,hh⟩ := hp
    exact ⟨h,hH,fun k => by rw [he k,hs]; exact hh⟩

theorem score_dominated_at_vcZero (H : Set (I → Option Bool))
    (hzero : ∀ i, ¬ PartialShatters H {i}) {h : I → Option Bool} (hh : h ∈ H)
    (i : I) (s : Bool) :
    partialScore s (h i) ≤ sign s * sign (preferred H i) := by
  classical
  have hplus : h i = some true → preferred H i = true := by
    intro hp
    unfold preferred
    rw [if_pos ⟨h,hh,hp⟩]
  have hminus : h i = some false → preferred H i = false := by
    intro hm
    unfold preferred
    rw [if_neg]
    exact fun hp => hzero i (singleton_shatters H i hp ⟨h,hh,hm⟩)
  cases hs : s
  · by_cases h : h i = some false
    · simp [partialScore, sign, h, hminus h]
    · cases pref : preferred H i <;> norm_num [partialScore, sign, h, pref]
  · by_cases h : h i = some true
    · simp [partialScore, sign, h, hplus h]
    · cases pref : preferred H i <;> norm_num [partialScore, sign, h, pref]

theorem sum_sign_coordinate (i : I) :
    (∑ s : I → Bool, sign (s i)) = 0 := by
  have h := AbsolutePAC.sum_average_update i (fun s => sign (s i))
  simp [sign] at h
  exact h.symm

theorem rademacher_partial_vcZero (H : Set (I → Option Bool))
    (hzero : ∀ i, ¬ PartialShatters H {i}) (g : (I → Bool) → I → Option Bool)
    (hg : ∀ σ, g σ ∈ H) :
    (∑ σ : I → Bool, ∑ i : I, partialScore (σ i) (g σ i)) ≤ 0 := by
  calc
    _ ≤ ∑ σ : I → Bool, ∑ i : I, sign (σ i) * sign (preferred H i) :=
      Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun i _ =>
        score_dominated_at_vcZero H hzero (hg σ) i (σ i)
    _ = 0 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, sum_sign_coordinate, zero_mul, Finset.sum_const_zero]

end AbsolutePAC.Threshold

#print axioms AbsolutePAC.Threshold.rademacher_partial_vcZero

namespace AbsolutePAC.Threshold

open Set MeasureTheory
open scoped BigOperators

variable {I F : Type*} [DecidableEq I] [Fintype I] [Nonempty F]

theorem score_integrable {R a : ℝ} (ha : 0 < a) (s : Bool) (u : ℝ) :
    IntegrableOn (score s a u) (Icc (-R+a) (R-a)) := by
  let ν := volume.restrict (Icc (-R+a) (R-a))
  have hfin : IsFiniteMeasure ν := by
    dsimp [ν]
    infer_instance
  letI : IsFiniteMeasure ν := hfin
  change Integrable (fun t => score s a u t) ν
  simp_rw [score_eq s ha u]
  exact ((integrable_const (2 : ℝ)).indicator (matchSet_measurable s a u)).sub
    (integrable_const 1)

theorem single_scale_from_envelope (v : F → I → ℝ) {R a B : ℝ}
    (ha : 0 < a) (haR : a ≤ R) (hv : ∀ f i, v f i ∈ Icc (-R) R)
    (envelope : (I → Bool) → ℝ → ℝ)
    (heI : ∀ σ, IntegrableOn (envelope σ) (Icc (-R+a) (R-a)))
    (he : ∀ σ f t, t ∈ Icc (-R+a) (R-a) →
      (∑ i, score (σ i) a (v f i) t) ≤ envelope σ t)
    (heB : ∀ t, t ∈ Icc (-R+a) (R-a) →
      (∑ σ, envelope σ t) ≤ (Fintype.card (I → Bool) : ℝ) * B) :
    (∑ σ : I → Bool, AbsolutePAC.support Finset.univ v σ) /
      Fintype.card (I → Bool) ≤ Fintype.card I * a + (R-a)*B := by
  let S := Icc (-R+a) (R-a)
  have signSame (s : Bool) : sign s = AbsolutePAC.signReal s := by cases s <;> rfl
  have hh (σ : I → Bool) : AbsolutePAC.support Finset.univ v σ ≤
      Fintype.card I * a + (∫ t in S, envelope σ t) / 2 := by
    unfold AbsolutePAC.support
    apply ciSup_le
    intro f
    have h (i : I) : AbsolutePAC.signReal (σ i) * v f i ≤
        a + (∫ t in S, score (σ i) a (v f i) t) / 2 := by
      rw [← signSame]
      change _ ≤ a + (∫ t in Icc (-R+a) (R-a), _) / 2
      rw [threshold_integration (σ i) ha haR (hv f i)]
      exact le_max_left _ _
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => h i)
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← integral_finset_sum Finset.univ
      (fun i _ => score_integrable ha (σ i) (v f i))] at hs
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    have hmono : (∫ t in S, ∑ i, score (σ i) a (v f i) t) ≤
        ∫ t in S, envelope σ t := by
      apply setIntegral_mono_on
      · exact integrable_finset_sum _ (fun i _ => score_integrable ha (σ i) (v f i))
      · exact heI σ
      · exact measurableSet_Icc
      · exact fun t ht => he σ f t ht
    linarith
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (I → Bool))) (fun σ _ => hh σ)
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← integral_finset_sum Finset.univ
    (fun σ _ => heI σ)] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hmono : (∫ t in S, ∑ σ, envelope σ t) ≤
      ∫ _ in S, ((Fintype.card (I → Bool) : ℝ) * B) := by
    apply setIntegral_mono_on
    · exact integrable_finset_sum _ (fun σ _ => heI σ)
    · exact integrableOn_const.2 (.inr (measure_Icc_lt_top))
    · exact measurableSet_Icc
    · exact heB
  rw [setIntegral_const] at hmono
  have hS : volume.real S = 2*(R-a) := by
    change volume.real (Icc (-R+a) (R-a)) = _
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  rw [hS, smul_eq_mul] at hmono
  letI : Nonempty (I → Bool) := ⟨fun _ => false⟩
  have hc : 0 < (Fintype.card (I → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hc).2
  nlinarith only [hs, hmono]

end AbsolutePAC.Threshold

#print axioms AbsolutePAC.Threshold.single_scale_from_envelope
