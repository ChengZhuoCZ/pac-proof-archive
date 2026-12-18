import AbsolutePaper.ChainLocal

namespace AbsolutePAC.Partial

inductive ChainState
  | active (s : Bool)
  | frozen (v : ℝ)

noncomputable def majority (p q : ℝ) : Bool := decide (q ≤ p)

def oppositeMass (s : Bool) (p q : ℝ) : ℝ := if s then q else p

def ChainState.value : ChainState → ℝ
  | .active s => realSign s
  | .frozen v => v

noncomputable def ChainState.advance (p q : ℝ) : ChainState → ChainState
  | .frozen v => .frozen v
  | .active s => if p+q < 1/4 then .frozen (freeze s (oppositeMass s p q))
                 else .active (majority p q)

theorem majority_opposite (p q : ℝ) : oppositeMass (majority p q) p q = min p q := by
  by_cases h : q ≤ p
  · simp [oppositeMass,majority,h,min_eq_right h]
  · have h' : p ≤ q := le_of_lt (lt_of_not_ge h)
    simp [oppositeMass,majority,h,min_eq_left h']

theorem oppositeMass_nonneg (s : Bool) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ oppositeMass s p q := by cases s <;> simp [oppositeMass,hp,hq]

theorem oppositeMass_le_total (s : Bool) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    oppositeMass s p q ≤ p+q := by cases s <;> simp [oppositeMass] <;> linarith

theorem majority_change_mass (s : Bool) {p q : ℝ} (hr : 1/4 ≤ p+q)
    (h : s ≠ majority p q) : 1/8 ≤ oppositeMass s p q := by
  cases s
  · have ht : majority p q = true := by cases h' : majority p q <;> simp_all
    have hp : q ≤ p := by simpa [majority] using ht
    simp [oppositeMass]
    linarith
  · have ht : majority p q = false := by cases h' : majority p q <;> simp_all
    have hh : ¬ q ≤ p := by simpa [majority] using ht
    have hp : p ≤ q := (lt_of_not_ge hh).le
    simp [oppositeMass]
    linarith

theorem active_advance_sq_bound (s : Bool) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ((ChainState.advance p q (.active s)).value - realSign s)^2
      ≤ 32*oppositeMass s p q := by
  have hw := oppositeMass_nonneg s hp hq
  by_cases h : p+q < 1/4
  · simp only [ChainState.advance,h,if_true,ChainState.value]
    apply freeze_sq_increment s hw
    linarith [oppositeMass_le_total s hp hq]
  · simp only [ChainState.advance,h,if_false,ChainState.value]
    exact keep_active_sq_increment s (majority p q) hw (majority_change_mass s (le_of_not_gt h))

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.active_advance_sq_bound

namespace AbsolutePAC.Partial

noncomputable def runChain {Ω I : Type*} (initial : I → Bool) (p q : ℕ → Ω → I → ℝ) :
    ℕ → Ω → I → ChainState
  | 0, _, i => .active (initial i)
  | j+1, z, i => ChainState.advance (p j z i) (q j z i) (runChain initial p q j z i)

theorem runChain_frozen_stays {Ω I : Type*} (initial : I → Bool)
    (p q : ℕ → Ω → I → ℝ) (z : Ω) (i : I) {j : ℕ} {v : ℝ}
    (h : runChain initial p q j z i = .frozen v) :
    ∀ k : ℕ, runChain initial p q (j+k) z i = .frozen v := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.add_succ]
    change ChainState.advance (p (j+k) z i) (q (j+k) z i) (runChain initial p q (j+k) z i) = _
    rw [ih]
    rfl

theorem runChain_step_sq {Ω I : Type*} (initial : I → Bool)
    (p q : ℕ → Ω → I → ℝ) (z : Ω) (i : I) (j : ℕ)
    (hp : 0 ≤ p j z i) (hq : 0 ≤ q j z i) :
    ((runChain initial p q (j+1) z i).value -
      (runChain initial p q j z i).value)^2 ≤
      match runChain initial p q j z i with
      | .active s => 32*oppositeMass s (p j z i) (q j z i)
      | .frozen _ => 0 := by
  rw [runChain]
  cases h : runChain initial p q j z i with
  | active s => exact active_advance_sq_bound s hp hq
  | frozen v => simp [ChainState.advance,ChainState.value]

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.runChain_step_sq
