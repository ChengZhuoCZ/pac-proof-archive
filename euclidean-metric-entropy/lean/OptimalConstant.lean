import CoverNumberUpper
import SharpnessClosed

namespace CriticalEntropy

/-- The paper's defining set of closed-ball entropy ratios; zero-fat cases are excluded. -/
def criticalRatios : Set ℝ :=
  {q | ∃ (n : ℕ) (V : Set (Fin n → ℝ)) (γ ε : ℝ),
    0 < n ∧ V.Nonempty ∧ V ⊆ Cube n ∧ 0 < γ ∧ γ ≤ 2 ∧ 0 < ε ∧ ε < 1 ∧
    0 < fatDim V γ ∧ q =
      Real.log (finiteCoverNumber V (γ/2+ε) false:ℝ) /
        ((fatDim V γ:ℝ)*Real.log (Real.exp 1/ε))}

noncomputable def Cstar : ℝ := sSup criticalRatios

private theorem log_scale_pos {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    0 < Real.log (Real.exp 1/ε) := by
  apply Real.log_pos
  apply (lt_div_iff₀ hε).mpr
  rw [one_mul]
  exact hε'.trans_le (Real.one_le_exp (by norm_num))

/-- After establishing existence of a finite universal upper constant, the actual
supremum of closed-ball entropy ratios is at least two. -/
theorem critical_Cstar_ge_two (h : SingleLogTarget) : 2 ≤ Cstar := by
  obtain ⟨C,hC,hcov⟩ := cover_numbers_at_critical_scale h
  have hB : BddAbove criticalRatios := by
    refine ⟨C,?_⟩
    rintro r ⟨n,V,γ,ε,hn,hV,hbox,hγ,hγ₂,hε,hε',hd,rfl⟩
    obtain ⟨_,_,hu⟩ := hcov n hn V hV hbox γ ε hγ hγ₂ hε hε' false
    apply (div_le_iff₀ (mul_pos (by exact_mod_cast hd) (log_scale_pos hε hε'))).mpr
    simpa only [mul_assoc] using hu
  apply binary_chain_closed_constant_ge_two
  intro n hn V hV hbox γ ε hγ hγ₂ hε hε'
  obtain ⟨hp,hCover,hu⟩ := hcov n hn V hV hbox γ ε hγ hγ₂ hε hε' false
  refine ⟨finiteCoverNumber V (γ/2+ε) false,hp,hCover,?_⟩
  by_cases hd : fatDim V γ = 0
  · simpa only [hd,Nat.cast_zero,mul_zero,zero_mul] using hu
  · have hdp := Nat.pos_of_ne_zero hd
    have hr : Real.log (finiteCoverNumber V (γ/2+ε) false:ℝ) /
          ((fatDim V γ:ℝ)*Real.log (Real.exp 1/ε)) ∈ criticalRatios :=
      ⟨n,V,γ,ε,hn,hV,hbox,hγ,hγ₂,hε,hε',hdp,rfl⟩
    have hh := (div_le_iff₀ (mul_pos (by exact_mod_cast hdp) (log_scale_pos hε hε'))).mp
      (le_csSup hB hr)
    simpa only [Cstar,mul_assoc] using hh

#print axioms critical_Cstar_ge_two
end CriticalEntropy
