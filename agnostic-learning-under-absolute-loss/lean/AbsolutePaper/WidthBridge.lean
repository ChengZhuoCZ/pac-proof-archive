import AbsolutePaper.Threshold
import AbsolutePaper.PartialPotential

namespace AbsolutePAC.Threshold

open scoped BigOperators
variable {I X F : Type*}

def ListFatShatters {k : ℕ} (f : F → X → ℝ) (x : Fin k → X) (a : ℝ) : Prop :=
  Function.Injective x ∧ ∃ r : Fin k → ℝ,
    ∀ σ : Fin k → Bool, ∃ θ : F, ∀ j, a ≤ sign (σ j) * (f θ (x j)-r j)

theorem listThreshold_to_fat {k : ℕ} (f : F → X → ℝ) (x : I → X) (idx : Fin k → I)
    {a t : ℝ} (ha : 0 < a)
    (hs : Partial.Shatters (thresholdClass f x a t) idx) :
    ListFatShatters f (x ∘ idx) a := by
  constructor
  · classical
    intro j l he
    by_contra hn
    let s : Fin k → Bool := fun z => decide (z = j)
    obtain ⟨g,⟨θ,rfl⟩,hg⟩ := hs s
    have h₁ := hg j
    have h₂ := hg l
    change x (idx j) = x (idx l) at he
    simp [s,Ne.symm hn] at h₁ h₂
    rw [he,h₂] at h₁
    contradiction
  · refine ⟨fun _ => t,?_⟩
    intro s
    obtain ⟨g,⟨θ,rfl⟩,hg⟩ := hs s
    refine ⟨θ,?_⟩
    intro j
    have h := hg j
    change cut a (f θ (x (idx j))) t = some (s j) at h
    change a ≤ sign (s j) * (f θ (x (idx j))-t)
    cases hb : s j
    · have hminus : f θ (x (idx j)) ≤ t-a := by
        unfold cut at h
        split at h
        · simp [hb] at h
        · split at h <;> simp_all
      simp only [sign,Bool.false_eq_true,if_false,neg_mul,one_mul]
      linarith
    · have hplus : t+a ≤ f θ (x (idx j)) := by
        unfold cut at h
        split at h
        · assumption
        · split at h <;> simp_all
      simp only [sign,if_true,one_mul]
      linarith

theorem threshold_cutoff_of_fat {d : ℕ} (f : F → X → ℝ) (x : I → X)
    {a t : ℝ} (ha : 0 < a)
    (hf : ∀ xs : Fin (d+1) → X, ¬ ListFatShatters f xs a) :
    ∀ idx : Fin (d+1) → I, ¬ Partial.Shatters (thresholdClass f x a t) idx :=
  fun idx h => hf (x ∘ idx) (listThreshold_to_fat f x idx ha h)

end AbsolutePAC.Threshold

#print axioms AbsolutePAC.Threshold.threshold_cutoff_of_fat
