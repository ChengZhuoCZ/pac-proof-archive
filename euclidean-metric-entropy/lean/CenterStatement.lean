import Discrete
import FiniteLaw
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

abbrev Test (m B : ℕ) := Fin m × {t : Fin B // 0 < t.val}

def strictTest {Row : Type*} {m B : ℕ} (x : Row → Fin m → ℕ)
    (j : Test m B) (sign : Bool) (r : Row) : Prop :=
  if sign then j.2.val.val < x r j.1 else x r j.1 < j.2.val.val

noncomputable def signedEvent {Row : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (S : Finset (Test m B × Bool)) : Finset Row := by
  classical
  exact Finset.univ.filter (fun r => ∀ j ∈ S, strictTest x j.1 j.2 r)

def weightMass {Row : Type*} [Fintype Row] (P : FiniteLaw Row) (E : Finset Row) : ℝ :=
  ∑ r ∈ E, P.w r

noncomputable def centerVal {m B : ℕ} (c : Fin m → Fin B) (i : Fin m) : ℝ :=
  ((c i).val : ℝ) + 1/2

/-- Conditional tests are written multiplicatively as a lower bound for
unconditional intersection mass. The admissibility threshold is positive. -/
def HereditarySignStable {Row : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (c : Fin m → Fin B) (P : FiniteLaw Row)
    (threshold δ σ : ℝ) : Prop :=
  ∀ S : Finset (Test m B × Bool), threshold ≤ weightMass P (signedEvent x S) →
    ∃ e : Fin m → ℝ, (∀ i, 0 ≤ e i ∧ e i ≤ 10 * (B : ℝ)) ∧
      (∑ i, e i ^ 2) / (m : ℝ) ≤ δ * σ ∧
      ∀ j : Test m B, e j.1 < |centerVal c j.1 - (j.2.val.val : ℝ)| →
        weightMass P (signedEvent x (insert (j, decide ((j.2.val.val : ℝ) < centerVal c j.1)) S)) ≥
          weightMass P (signedEvent x S) / 8

/-- Exact target statement of the center-counting proposition; not a proof. -/
def CenterCountingTarget : Prop :=
  ∃ K₀ K₁ δ₀ : ℝ, 0 < K₀ ∧ 0 < K₁ ∧ 0 < δ₀ ∧
    ∀ {m B d : ℕ}, 0 < m → 2 ≤ B → 0 < d →
    ∀ {Row I : Type} [Fintype Row] [Fintype I], Nonempty Row →
    ∀ (x : Row → Fin m → ℕ), (∀ r i, x r i ≤ B) →
    (∀ T : Finset (Fin m × ℕ), (∀ j ∈ T, 0 < j.2 ∧ j.2 < B) → StrictShatters (Set.range x) T → T.card ≤ d) →
    ∀ (τ σ : ℝ), 0 < τ → τ < 1/8 → τ ≤ σ → σ ≤ (B : ℝ)^2 →
    let R := d * Real.log (Real.exp 1 * B / τ)
    ∀ (c : I → Fin m → Fin B) (P : I → FiniteLaw Row),
    (∀ i j, i ≠ j →
      σ < (∑ k, (centerVal (c i) k - centerVal (c j) k)^2) / (m : ℝ)) →
    (∀ i, HereditarySignStable x (c i) (P i) (Real.exp (-K₁ * R)) δ₀ σ) →
    (Fintype.card I : ℝ) ≤ Real.exp (K₀ * R)

theorem signedEvent_antitone {Row : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) {S T : Finset (Test m B × Bool)} (h : S ⊆ T) :
    signedEvent x T ⊆ signedEvent x S := by
  classical
  intro r hr
  simp only [signedEvent, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  exact fun j hj => hr j (h hj)

theorem mass_mono {Row : Type*} [Fintype Row] (P : FiniteLaw Row)
    {E E' : Finset Row} (h : E ⊆ E') : weightMass P E ≤ weightMass P E' := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => P.w_nonneg i)

theorem mass_full {Row : Type*} [Fintype Row] (P : FiniteLaw Row) :
    weightMass P Finset.univ = 1 := P.w_sum

theorem extension_merit {a b : ℝ} {k s : ℕ}
    (h₁ : ((8 : ℝ) ^ (k + s))⁻¹ ≤ a) (h₂ : a / 8 ≤ b) :
    ((8 : ℝ) ^ (k + (s+1)))⁻¹ ≤ b := by
  rw [← Nat.add_assoc, pow_succ, mul_inv]
  convert (div_le_div_of_nonneg_right h₁ (by norm_num : (0 : ℝ) ≤ 8)).trans h₂ using 1 <;>
    rw [div_eq_mul_inv]

end CenterCount
#print axioms CenterCount.signedEvent_antitone
#print axioms CenterCount.mass_mono
#print axioms CenterCount.mass_full
#print axioms CenterCount.extension_merit
