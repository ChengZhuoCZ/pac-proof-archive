import FiniteLaw

namespace CriticalEntropy
open scoped BigOperators

open FiniteLaw

/-- Average over a list of (n) i.i.d. increments; final payoff is the one-sided maximum. -/
noncomputable def supWalk {Y R : Type*} [Fintype Y] (P : FiniteLaw Y)
    (f : Y → R → ℝ) : ℕ → (R → ℝ) → ℝ
  | 0, a => ⨆ r, a r
  | n+1, a => P.E (fun y => supWalk P f n (fun r => a r + f y r))

variable {Y R : Type*} [Fintype Y] [Fintype R] [Nonempty R]

theorem supWalk_mono (P : FiniteLaw Y) (f : Y → R → ℝ) (n : ℕ)
    {a b : R → ℝ} (h : ∀ r, a r ≤ b r) : supWalk P f n a ≤ supWalk P f n b := by
  induction n generalizing a b with
  | zero =>
    exact ciSup_mono (Set.finite_range b).bddAbove h
  | succ n ih =>
    exact P.E_mono (fun y => ih (fun r => add_le_add_right (h r) _))

theorem finiteE_comm (P : FiniteLaw Y) (f : Y → Y → ℝ) :
    P.E (fun i => P.E (f i)) = P.E (fun j => P.E (fun i => f i j)) := by
  unfold E
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem supWalk_jensen (P : FiniteLaw Y) (f : Y → R → ℝ) (n : ℕ)
    (a : Y → R → ℝ) :
    supWalk P f n (fun r => P.E (fun y => a y r)) ≤
    P.E (fun y => supWalk P f n (a y)) := by
  induction n generalizing a with
  | zero =>
    apply ciSup_le
    intro r
    exact P.E_mono (fun y => le_ciSup (f := a y) (Set.finite_range _).bddAbove r)
  | succ n ih =>
    simp only [supWalk]
    rw [← finiteE_comm]
    apply P.E_mono
    intro z
    have hh : (fun r => P.E (fun y => a y r) + f z r) =
        (fun r => P.E (fun y => a y r + f z r)) := by
      funext r
      simp [E_add, E_const]
    rw [hh]
    exact ih (fun y r => a y r + f z r)

noncomputable def pairDiffWalk (P : FiniteLaw Y) (f : Y → R → ℝ) :
    ℕ → (R → ℝ) → ℝ
  | 0, a => ⨆ r, a r
  | n+1, a => P.E (fun z => P.E (fun y =>
      pairDiffWalk P f n (fun r => a r + (f y r - f z r))))

theorem supWalk_center_le_pairDiff (P : FiniteLaw Y) (f : Y → R → ℝ) (n : ℕ)
    (a : R → ℝ) :
    supWalk P (fun z r => P.E (fun y => f y r) - f z r) n a ≤ pairDiffWalk P f n a := by
  induction n generalizing a with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [supWalk, pairDiffWalk]
    apply P.E_mono
    intro z
    let C (z : Y) (r : R) := P.E (fun y => f y r) - f z r
    let g (y : Y) (r : R) := a r + (f y r - f z r)
    have hg : (fun r => a r + C z r) = (fun r => P.E (fun y => g y r)) := by
      funext r
      simp [g, C, E_add, E_sub, E_const]
    change supWalk P C n (fun r => a r + C z r) ≤ _
    rw [hg]
    exact (supWalk_jensen P C n g).trans (P.E_mono fun y => ih (g y))

/-- Draw one random sign in each recursion layer. -/
noncomputable def signWalk (P : FiniteLaw Y) (f : Y → R → ℝ) :
    ℕ → (R → ℝ) → ℝ
  | 0, a => ⨆ r, a r
  | n+1, a => P.E (fun y =>
      (signWalk P f n (fun r => a r + f y r) +
       signWalk P f n (fun r => a r - f y r)) / 2)

theorem pairDiffWalk_le_signWalk (P : FiniteLaw Y) (f : Y → R → ℝ) (n : ℕ)
    (a b : R → ℝ) :
    pairDiffWalk P f n (fun r => a r+b r) ≤ signWalk P f n a + signWalk P f n b := by
  induction n generalizing a b with
  | zero =>
    apply ciSup_le
    intro r
    exact add_le_add (le_ciSup (f := a) (Set.finite_range _).bddAbove r)
      (le_ciSup (f := b) (Set.finite_range _).bddAbove r)
  | succ n ih =>
    simp only [pairDiffWalk, signWalk]
    let F (z y : Y) := pairDiffWalk P f n (fun r => a r+b r+(f y r-f z r))
    change P.E (fun z => P.E (F z)) ≤ _
    have hsym : P.E (fun z => P.E (F z)) =
        P.E (fun z => P.E (fun y => (F z y + F y z)/2)) := by
      simp_rw [div_eq_mul_inv, mul_comm _ (2:ℝ)⁻¹, E_smul, E_add]
      rw [← finiteE_comm P F]
      ring
    rw [hsym]
    let A (y : Y) := (signWalk P f n (fun r => a r + f y r) +
      signWalk P f n (fun r => a r - f y r))/2
    let B (y : Y) := (signWalk P f n (fun r => b r + f y r) +
      signWalk P f n (fun r => b r - f y r))/2
    have hAB (z y : Y) : (F z y+F y z)/2 ≤ A y + B z := by
      have h1 := ih (fun r => a r + f y r) (fun r => b r - f z r)
      have h2 := ih (fun r => a r - f y r) (fun r => b r + f z r)
      have e1 : (fun r => a r + f y r + (b r - f z r)) =
          (fun r => a r+b r+(f y r-f z r)) := by funext r; ring
      have e2 : (fun r => a r - f y r + (b r + f z r)) =
          (fun r => a r+b r+(f z r-f y r)) := by funext r; ring
      rw [e1] at h1
      rw [e2] at h2
      change F z y ≤ _ at h1
      change F y z ≤ _ at h2
      dsimp [A,B]
      linarith
    change _ ≤ P.E A + P.E B
    refine (P.E₂_mono hAB).trans_eq ?_
    unfold E₂
    simp [E_add,E_const]

theorem oneSidedSymmetrization (P : FiniteLaw Y) (f : Y → R → ℝ) (n : ℕ) :
    supWalk P (fun z r => P.E (fun y => f y r) - f z r) n (fun _ => 0)
      ≤ 2 * signWalk P f n (fun _ => 0) := by
  refine (supWalk_center_le_pairDiff P f n _).trans ?_
  simpa [two_mul] using pairDiffWalk_le_signWalk P f n (fun _ => 0) (fun _ => 0)

#print axioms oneSidedSymmetrization
end CriticalEntropy
