import Definitions

namespace CriticalEntropy

/-- Off the finite-cover domain this definition returns zero. The main theorem
derives existence of a positive finite cover at both specified radii. -/
noncomputable def finiteCoverNumber {n : ℕ} (V : Set (Fin n → ℝ)) (r : ℝ)
    (isOpen : Bool) : ℕ := by
  classical
  exact if h : ∃ k, Covers V r k isOpen then Nat.find h else 0

theorem coverNumber_pos_le {n k : ℕ} {V : Set (Fin n → ℝ)} {r : ℝ} {isOpen : Bool}
    (hV : V.Nonempty) (h : Covers V r k isOpen) :
    Covers V r (finiteCoverNumber V r isOpen) isOpen ∧
      0 < finiteCoverNumber V r isOpen ∧ finiteCoverNumber V r isOpen ≤ k := by
  classical
  let hex : ∃ k, Covers V r k isOpen := ⟨k,h⟩
  unfold finiteCoverNumber
  rw [dif_pos hex]
  have hcov := Nat.find_spec hex
  refine ⟨hcov,?_,Nat.find_min' hex h⟩
  obtain ⟨x,hx⟩ := hV
  obtain ⟨z,hz⟩ := hcov
  obtain ⟨i,hi⟩ := hz x hx
  exact (Nat.zero_le i.val).trans_lt i.isLt

theorem closed_of_open_cover {n k : ℕ} {V : Set (Fin n → ℝ)} {r : ℝ}
    (h : Covers V r k true) : Covers V r k false := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := hz x hx
  exact ⟨i,hi.le⟩

theorem cover_numbers_at_critical_scale (h : SingleLogTarget) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
      ∀ (V : Set (Fin n → ℝ)), V.Nonempty → V ⊆ Cube n →
      ∀ (γ ε : ℝ), 0 < γ → γ ≤ 2 → 0 < ε → ε < 1 →
      ∀ isOpen : Bool,
        let N := finiteCoverNumber V (γ/2+ε) isOpen
        0 < N ∧ Covers V (γ/2+ε) N isOpen ∧
        Real.log (N:ℝ) ≤ C*(fatDim V γ:ℝ)*Real.log (Real.exp 1/ε) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro n hn V hV hcube γ ε hγ hγ' hε hε' isOpen
  obtain ⟨k,hk,hopen,hbound⟩ := h n hn V hV hcube γ ε hγ hγ' hε hε'
  have hcov : Covers V (γ/2+ε) k isOpen := by
    cases isOpen
    · exact closed_of_open_cover hopen
    · exact hopen
  obtain ⟨hN,hNpos,hNk⟩ := coverNumber_pos_le hV hcov
  have hNpos' : 0 < (finiteCoverNumber V (γ/2+ε) isOpen:ℝ) := by exact_mod_cast hNpos
  refine ⟨hNpos,hN,(Real.log_le_log hNpos' ?_).trans hbound⟩
  exact_mod_cast hNk

#print axioms cover_numbers_at_critical_scale
end CriticalEntropy
