import AbsolutePaper.ChainLocal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field

namespace AbsolutePAC.Partial

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

noncomputable def indicatorMass (p : Ω → ℝ) (E : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω, if E ω then p ω else 0

theorem sum_three_piece (p : Ω → ℝ) (u : Ω → Option Bool) (s : Bool)
    (F : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (c₁ c₂ c₃ : ℝ)
    (h₁ : ∀ ω, u ω = some s → F ω ≤ c₁)
    (h₂ : ∀ ω, u ω = some (!s) → F ω ≤ c₂)
    (h₃ : ∀ ω, u ω = none → F ω ≤ c₃) :
    (∑ ω, p ω * F ω) ≤
      c₁ * indicatorMass p (fun ω => u ω = some s) +
      c₂ * indicatorMass p (fun ω => u ω = some (!s)) +
      c₃ * indicatorMass p (fun ω => u ω = none) := by
  classical
  unfold indicatorMass
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  have hex : u ω = none ∨ ∃ b, u ω = some b := by
    cases u ω with
    | none => exact Or.inl rfl
    | some b => exact Or.inr ⟨b,rfl⟩
  rcases hex with hu | ⟨b,hu⟩
  ·
    simp [hu]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (h₃ ω hu) (hp ω)
  · cases s <;> cases b <;> simp [hu] <;>
      first
      | simpa [mul_comm] using mul_le_mul_of_nonneg_left (h₁ ω hu) (hp ω)
      | simpa [mul_comm] using mul_le_mul_of_nonneg_left (h₂ ω hu) (hp ω)

theorem freezing_cell_error (p : Ω → ℝ) (u : Ω → Option Bool) (σ : Ω → Bool) (s : Bool)
    (hp : ∀ ω, 0 ≤ p ω) {r w : ℝ} (hr : r ≤ 1/4) (hw : 0 ≤ w) (hw' : w ≤ r)
    (h₁ : indicatorMass p (fun ω => u ω = some s) ≤ r)
    (h₂ : indicatorMass p (fun ω => u ω = some (!s)) = w)
    (h₃ : indicatorMass p (fun ω => u ω = none) = 1-r) :
    (∑ ω, p ω * (score (σ ω) (u ω) - realSign (σ ω) * freeze s w)) ≤ 0 := by
  have h := sum_three_piece p u s
    (fun ω => score (σ ω) (u ω)-realSign (σ ω)*freeze s w) hp
    (4*w) 2 (-4*w)
    (fun ω he => by simp only [he]; exact freeze_pointwise_major s (σ ω) hw)
    (fun ω he => by simp only [he]; exact freeze_pointwise_minor s (σ ω) hw (by linarith))
    (fun ω he => by simp only [he]; exact freeze_pointwise_undef s (σ ω) (by linarith))
  rw [h₂,h₃] at h
  have hmono := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4*w)
  have hn := freeze_conditioned_error hr hw
  linarith only [h,hmono,hn]

theorem active_cell_error (p : Ω → ℝ) (u : Ω → Option Bool) (σ : Ω → Bool) (s : Bool)
    (hp : ∀ ω, 0 ≤ p ω) :
    (∑ ω, p ω * (score (σ ω) (u ω) - realSign (σ ω)*realSign s)) ≤
      2 * indicatorMass p (fun ω => u ω = some (!s)) := by
  simpa using sum_three_piece p u s
    (fun ω => score (σ ω) (u ω)-realSign (σ ω)*realSign s) hp 0 2 0
    (fun ω he => by simp only [he]; exact active_pointwise_major s (σ ω))
    (fun ω he => by simp only [he]; exact active_pointwise_minor s (σ ω))
    (fun ω he => by simp only [he]; exact active_pointwise_undef s (σ ω))

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.freezing_cell_error
#print axioms AbsolutePAC.Partial.active_cell_error
