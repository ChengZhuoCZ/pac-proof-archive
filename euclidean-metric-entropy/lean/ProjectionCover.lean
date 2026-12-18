import Definitions

namespace CriticalEntropy

/-- Reducing external covers along an embedding only requires a contraction on their
centers; the image's centers are not required to belong to the sampled class. -/
theorem covers_transfer_external {α β : Type*} {n k : ℕ}
    {V : Set (Fin n → ℝ)} (W : Set α) (φ : (Fin n → ℝ) → α)
    (P : β → Fin n → ℝ) (distSq : α → β → ℝ) (r : ℝ)
    (hφ : ∀ x ∈ V, φ x ∈ W)
    (hP : ∀ x ∈ V, ∀ g, sqEuclidean x (P g) ≤ (n:ℝ)*distSq (φ x) g)
    (h : ∃ z : Fin k → β, ∀ f ∈ W, ∃ j, distSq f (z j) ≤ r^2) :
    Covers V r k false := by
  obtain ⟨z,hz⟩ := h
  refine ⟨P ∘ z, ?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := hz (φ x) (hφ x hx)
  exact ⟨j, (hP x hx (z j)).trans (mul_le_mul_of_nonneg_left hj (by positivity))⟩

#print axioms covers_transfer_external
end CriticalEntropy
