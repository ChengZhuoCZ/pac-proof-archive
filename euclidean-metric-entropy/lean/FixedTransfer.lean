import ProjectionCover
import FiniteLower

namespace CriticalEntropy

/-- Uniform transfer from finite block samples: all that remains at the function-class
level is the step embedding and the bound for its cell-average projection. -/
theorem fixed_lower_of_block_embeddings {α β : Type*} {d k : ℕ}
    {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) (W : Set α)
    (distSq : α → β → ℝ)
    (hEmb : ∀ m : ℕ, 2 ≤ m →
      ∃ (φ : (Fin (d*m) → ℝ) → α) (P : β → Fin (d*m) → ℝ),
        ∀ x ∈ blockSwitch d m ((1-1/(m:ℝ))/2), φ x ∈ W ∧
          ∀ g, sqEuclidean x (P g) ≤ ((d*m:ℕ):ℝ)*distSq (φ x) g)
    (h : ∃ z : Fin k → β, ∀ f ∈ W, ∃ j, distSq f (z j) ≤ (1/2+ε)^2) :
    (ε⁻¹ / (17*Real.exp (5/2)))^d ≤ (k:ℝ) := by
  obtain ⟨m,hm⟩ := exists_nat_ge (max (2:ℝ) ε⁻¹)
  have hm2 : 2 ≤ m := by exact_mod_cast (le_max_left (2:ℝ) ε⁻¹).trans hm
  have hme : ε⁻¹ ≤ (m:ℝ) := (le_max_right (2:ℝ) ε⁻¹).trans hm
  obtain ⟨φ,P,hP⟩ := hEmb m hm2
  have hcover := covers_transfer_external W φ P distSq (1/2+ε)
    (fun x hx => (hP x hx).1) (fun x hx => (hP x hx).2) h
  simpa [min_eq_right hme] using blockSwitch_closed_cover_lower hm2 he he1 hcover

#print axioms fixed_lower_of_block_embeddings
end CriticalEntropy
