import BlockSwitch
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

namespace CriticalEntropy

abbrev ThresholdDomain (d : ℕ) := Fin d × Set.Ioc (0 : ℝ) 1

def thresholdClass (d : ℕ) : Set (ThresholdDomain d → ℝ) :=
  {f | Measurable f ∧ (∀ p, f p ∈ Set.Ioo (-1 : ℝ) 1 ∧ f p ≠ 0) ∧
    ∃ t : Fin d → ℝ, (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ p, 0 < f p ↔ (p.2 : ℝ) ≤ t p.1}

def UnitShatters {α : Type*} (V : Set (α → ℝ)) (I : Finset α) : Prop :=
  ∃ v : α → ℝ, ∀ s : α → Bool, ∃ f ∈ V, ∀ i ∈ I,
    if s i then 1/2 ≤ f i-v i else 1/2 ≤ v i-f i

theorem thresholdClass_shattered_card {d : ℕ} {I : Finset (ThresholdDomain d)}
    (hI : UnitShatters (thresholdClass d) I) : I.card ≤ d := by
  classical
  obtain ⟨v,hv⟩ := hI
  have ordered {f g : ThresholdDomain d → ℝ} (hf : f ∈ thresholdClass d)
      (hg : g ∈ thresholdClass d) (i : ThresholdDomain d) (h : 1 ≤ f i-g i) :
      0 < f i ∧ g i < 0 := by
    have h₁ := (hf.2.1 i).1.2
    have h₂ := (hg.2.1 i).1.1
    constructor <;> linarith
  have exclude (i j : ThresholdDomain d) (hi : i ∈ I) (hj : j ∈ I)
      (he : i.1 = j.1) (hl : (i.2 : ℝ) < j.2) : False := by
    have hji : j ≠ i := by intro h; subst j; exact lt_irrefl _ hl
    obtain ⟨f,hf,ht⟩ := hv (fun k => decide (k ≠ i))
    obtain ⟨u,hu,hs⟩ := hv (fun _ => true)
    obtain ⟨w,hw,hr⟩ := hv (fun _ => false)
    have ht₁ := ht i hi
    have ht₂ := ht j hj
    have hs₁ := hs i hi
    have hr₂ := hr j hj
    simp [hji] at ht₁ ht₂ hs₁ hr₂
    have h₁ := (ordered hu hf i (by linarith [ht₁,hs₁])).2
    have h₂ := (ordered hf hw j (by linarith [ht₂,hr₂])).1
    obtain ⟨t,_,h⟩ := hf.2.2
    have hh := (h j).mp h₂
    rw [← he] at hh
    have P := (h i).mpr (hl.le.trans hh)
    linarith
  have H := Finset.card_le_card_of_injOn (s := I) (t := Finset.univ)
    Prod.fst (fun _ _ => Finset.mem_univ _) (by
      intro i hi j hj h
      rcases lt_trichotomy (i.2 : ℝ) j.2 with hl|he|hg
      · exact (exclude i j hi hj h hl).elim
      · exact Prod.ext h (Subtype.ext he)
      · exact (exclude j i hj hi h.symm hg).elim)
  simpa using H

theorem thresholdClass_shattered_exists (d : ℕ) :
    ∃ I : Finset (ThresholdDomain d), I.card = d ∧ UnitShatters (thresholdClass d) I := by
  classical
  let first (i : Fin d) : ThresholdDomain d := (i, ⟨1/2, by constructor <;> norm_num⟩)
  have hf : Function.Injective first := fun i j h => congrArg Prod.fst h
  refine ⟨Finset.univ.image first, by simp [Finset.card_image_of_injective _ hf], ?_⟩
  refine ⟨fun _ => 0, fun s => ?_⟩
  let f : Fin d → ℝ := fun i => if s (first i) then 3/4 else -3/4
  refine ⟨f ∘ Prod.fst, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (measurable_of_finite f).comp measurable_fst
  · intro p
    simp only [Function.comp_apply, f]
    split <;> norm_num
  · refine ⟨fun i => if s (first i) then 1 else 0, ?_, ?_⟩
    · intro i
      change (if s (first i) then (1:ℝ) else 0) ∈ Set.Icc 0 1
      split <;> simp
    · intro p
      simp only [Function.comp_apply, f]
      have h₀ := p.2.property.1
      have h₁ := p.2.property.2
      split <;> norm_num <;> linarith
  · intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    change (if s (first i) then 1/2 ≤ f i - 0 else 1/2 ≤ 0 - f i)
    unfold f
    split <;> norm_num

#print axioms thresholdClass_shattered_card
#print axioms thresholdClass_shattered_exists
end CriticalEntropy
