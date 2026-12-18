import Switching
import Mathlib.Tactic.FieldSimp

namespace CriticalEntropy

/-- Even along the one-block switching family, any valid universal constant is at least 2. -/
theorem binary_chain_constant_ge_two {C : ℝ}
    (hC : ∀ (n : ℕ), 0 < n →
      ∀ (V : Set (Fin n → ℝ)), V.Nonempty → V ⊆ Cube n →
        ∀ (γ ε : ℝ), 0 < γ → γ ≤ 2 → 0 < ε → ε < 1 →
          ∃ k : ℕ, 0 < k ∧ Covers V (γ/2+ε) k true ∧
            Real.log (k:ℝ) ≤ C * (fatDim V γ : ℝ) * Real.log (Real.exp 1/ε)) :
    2 ≤ C := by
  by_contra! hlt
  let A := C*(1+Real.log 2)+Real.log 2
  let u := A/(2-C)
  obtain ⟨k, hk⟩ := exists_nat_gt (max 2 (Real.exp u))
  have hk₂ : (2:ℝ) < k := lt_of_le_of_lt (le_max_left _ _) hk
  have hkpos : (0:ℝ) < k := by linarith
  have hkn : 0 < k := by exact_mod_cast hkpos
  have hklog : u < Real.log (k:ℝ) := by
    rw [← Real.log_exp u]
    exact Real.log_lt_log (Real.exp_pos _) (lt_of_le_of_lt (le_max_right _ _) hk)
  have hgap : 0 < 2-C := by linarith
  have hstrict : A < (2-C)*Real.log (k:ℝ) := by
    have hh := (div_lt_iff₀ hgap).mp hklog
    linarith [mul_comm (Real.log (k:ℝ)) (2-C)]
  let γ : ℝ := 1/(k:ℝ)
  let ε : ℝ := 1/(2*(k:ℝ))
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγ₂ : γ ≤ 2 := by dsimp [γ]; rw [div_le_iff₀ hkpos]; linarith
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε₁ : ε < 1 := by
    dsimp [ε]
    rw [div_lt_iff₀ (by positivity : 0 < 2*(k:ℝ))]
    linarith
  have hrad : γ/2+ε = 1/(k:ℝ) := by
    dsimp [γ, ε]
    field_simp
    <;> ring
  have hcube : chain (k^2) ⊆ Cube (k^2) := by
    rintro _ ⟨t,rfl⟩ i
    change finRow _ t i ∈ Set.Icc _ _
    unfold finRow
    split <;> norm_num
  have hne : (chain (k^2)).Nonempty := ⟨finRow _ 0, ⟨0,rfl⟩⟩
  have hm : 0 < k^2 := Nat.pow_pos hkn
  obtain ⟨j,hj,hcover,hbound⟩ := hC _ hm _ hne hcube _ _ hγ hγ₂ hε hε₁
  rw [hrad] at hcover
  have hclosed : Covers (chain (k^2)) (1/(k:ℝ)) j false := by
    obtain ⟨z,hz⟩ := hcover
    refine ⟨z,fun x hx => ?_⟩
    obtain ⟨a,ha⟩ := hz x hx
    exact ⟨a, ha.le⟩
  have hmin := (inverse_radius_chain hkn).2 hclosed
  have hfloor : (((k^2+1:ℕ):ℝ)/2) ≤ (j:ℝ) := (Nat.ceil_le).mp hmin
  push_cast at hfloor
  have hnum : (k:ℝ)^2/2 ≤ j := by linarith
  have hlog := Real.log_le_log (show 0 < (k:ℝ)^2/2 by positivity) hnum
  rw [Real.log_div (by positivity : (k:ℝ)^2 ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
    Real.log_pow] at hlog
  have hg : Real.exp 1 / ε = Real.exp 1 * 2 * k := by
    dsimp [ε]
    field_simp
    <;> ring
  rw [fatDim_chain hm hγ hγ₂, hg,
    Real.log_mul (by positivity : Real.exp 1*2 ≠ 0) hkpos.ne',
    Real.log_mul (Real.exp_pos 1).ne' (by norm_num : (2:ℝ) ≠ 0), Real.log_exp] at hbound
  norm_num at hbound hlog
  dsimp [A] at hstrict
  linarith

#print axioms binary_chain_constant_ge_two
end CriticalEntropy
