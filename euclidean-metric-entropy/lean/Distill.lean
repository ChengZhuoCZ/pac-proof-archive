import Symmetrize
import SmoothBall

namespace CriticalEntropy

variable {Y R : Type*} [Fintype Y] [Fintype R] [Nonempty R]

/-- A lower bound holding on every leaf of the finite sample tree holds in expectation. -/
theorem le_supWalk_of_all_lists (P : FiniteLaw Y) (f : Y → R → ℝ) (n : ℕ)
    (a : R → ℝ) (q : ℝ)
    (h : ∀ L : List Y, L.length = n → ∃ r,
      q ≤ a r + (L.map (fun y => f y r)).sum) :
    q ≤ supWalk P f n a := by
  induction n generalizing a with
  | zero =>
    obtain ⟨r, hr⟩ := h [] rfl
    simp only [List.map_nil, List.sum_nil, add_zero] at hr
    exact hr.trans (le_ciSup (f := a) (Set.finite_range _).bddAbove r)
  | succ n ih =>
    simp only [supWalk]
    rw [← P.E_const q]
    apply P.E_mono
    intro y
    apply ih
    intro L hL
    obtain ⟨r, hr⟩ := h (y::L) (by simp [hL])
    exact ⟨r, by simpa only [List.map_cons, List.sum_cons, add_assoc] using hr⟩

/-- Strictly smaller expected deviation than total known mean mass gives a sample
that hits the positive support of each payoff. -/
theorem exists_sample_of_small_deviation (P : FiniteLaw Y) (f : Y → R → ℝ)
    (n : ℕ) (p : ℝ) (hmean : ∀ r, p ≤ P.E (fun y => f y r))
    (hdev : supWalk P (fun z r => P.E (fun y => f y r)-f z r) n (fun _ => 0) <
      (n:ℝ) * p) :
    ∃ L : List Y, L.length = n ∧ ∀ r, ∃ y ∈ L, 0 < f y r := by
  by_contra! hn
  apply (not_le_of_gt hdev)
  apply le_supWalk_of_all_lists
  intro L hL
  obtain ⟨r,hbad⟩ := hn L hL
  refine ⟨r, ?_⟩
  rw [zero_add]
  have H : ∀ L' : List Y, (∀ y ∈ L', f y r ≤ 0) →
      (L'.length:ℝ)*p ≤ (L'.map (fun z => P.E (fun y => f y r)-f z r)).sum := by
    intro L'
    induction L' with
    | nil => simp
    | cons y ys ih =>
      intro h
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
      have hp := hmean r
      have h0 := h y List.mem_cons_self
      have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
      linarith
  simpa only [hL] using H L hbad

#print axioms exists_sample_of_small_deviation
end CriticalEntropy
