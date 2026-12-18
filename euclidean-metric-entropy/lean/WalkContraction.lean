import Symmetrize
import Contraction

namespace CriticalEntropy

variable {Y R : Type*} [Fintype Y] [Fintype R] [Nonempty R]

theorem signWalk_step (P : FiniteLaw Y) (g : Y → R → ℝ) (n : ℕ)
    (a b : R → ℝ) (φ : ℝ → ℝ) (L : ℝ) (hlip : ∀ u v, |φ u - φ v| ≤ L * |u-v|) :
    signWalk P g n (fun r => a r + φ (b r)) + signWalk P g n (fun r => a r - φ (b r)) ≤
    signWalk P g n (fun r => a r + L * b r) + signWalk P g n (fun r => a r - L * b r) := by
  induction n generalizing a with
  | zero => exact oneSidedStep a b φ L hlip
  | succ n ih =>
    simp only [signWalk, ← P.E_add]
    apply P.E_mono
    intro y
    let c := g y
    change _ ≤ _
    have hab : ∀ r : R, a r + φ (b r) + c r = a r + c r + φ (b r) := by intro; ring
    have hab' : ∀ r : R, a r + φ (b r) - c r = a r - c r + φ (b r) := by intro; ring
    have hac : ∀ r : R, a r - φ (b r) + c r = a r + c r - φ (b r) := by intro; ring
    have hac' : ∀ r : R, a r - φ (b r) - c r = a r - c r - φ (b r) := by intro; ring
    have hbc : ∀ r : R, a r + L * b r + c r = a r + c r + L * b r := by intro; ring
    have hbc' : ∀ r : R, a r + L * b r - c r = a r - c r + L * b r := by intro; ring
    have hcc : ∀ r : R, a r - L * b r + c r = a r + c r - L * b r := by intro; ring
    have hcc' : ∀ r : R, a r - L * b r - c r = a r - c r - L * b r := by intro; ring
    dsimp [c] at hab hab' hac hac' hbc hbc' hcc hcc'
    simp only [hab, hab', hac, hac', hbc, hbc', hcc, hcc']
    linarith [ih (fun r => a r + c r), ih (fun r => a r - c r)]

theorem signWalk_contraction (P : FiniteLaw Y) (g : Y → R → ℝ) (n : ℕ)
    (a : R → ℝ) (φ : ℝ → ℝ) (L : ℝ) (hlip : ∀ u v, |φ u - φ v| ≤ L * |u-v|) :
    signWalk P (fun y r => φ (g y r)) n a ≤
    signWalk P (fun y r => L * g y r) n a := by
  induction n generalizing a with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [signWalk]
    apply P.E_mono
    intro y
    linarith [ih (fun r => a r + φ (g y r)), ih (fun r => a r - φ (g y r)),
      signWalk_step P (fun y r => L * g y r) n a (g y) φ L hlip]

#print axioms signWalk_contraction
end CriticalEntropy
