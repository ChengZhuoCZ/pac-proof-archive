import ShellInfrastructure
import Discrete

namespace CriticalEntropy

/-- Distributional integer-class lemma at squared radius `1/4 + 2τ`. -/
def HighMassTarget : Prop := by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧
    ∀ (S : Type) [Fintype S] (m B d : ℕ),
      0 < m → 2 ≤ B → 0 < d →
      ∀ (x : S → Fin m → ℕ),
        (∀ r i, x r i ≤ B) →
        (∀ A : Finset (Fin m × ℕ), StrictShatters (Set.range x) A → A.card ≤ d) →
        ∀ (τ : ℝ), 0 < τ → τ < 1/8 →
        ∀ μ : FiniteLaw S, ∃ y : Fin m → ℝ,
          Real.exp (-C*((d:ℝ)*Real.log (Real.exp 1*(B:ℝ)/τ))) ≤
            μ.mass (Finset.univ.filter (fun r =>
              (nL2 (fun i => (x r i:ℝ)-y i))^2 ≤ 1/4+2*τ))
  
end CriticalEntropy
