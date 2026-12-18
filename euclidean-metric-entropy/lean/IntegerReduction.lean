import Discrete

open scoped BigOperators
namespace CriticalEntropy

/-- The proposed integer-class bound, indexed by a finite coordinate type.
The theorem below proves the manuscript's main statement conditional on this precise proposition. -/
def IntegerCoverTarget : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι], 0 < Fintype.card ι →
    ∀ (B d : ℕ), 2 ≤ B → 0 < d →
    ∀ W : Set (ι → ℕ), W.Nonempty → (∀ x ∈ W, ∀ i, x i ≤ B) →
    (∀ T : Finset (ι × ℕ), (∀ t ∈ T, 1 ≤ t.2 ∧ t.2 < B) →
      StrictShatters W T → T.card ≤ d) →
    ∀ τ : ℝ, 0 < τ → τ < 1/8 →
    ∃ k : ℕ, 0 < k ∧
      (∃ y : Fin k → ι → ℝ, ∀ x ∈ W, ∃ j,
        nL2 (fun p => (x p:ℝ)-y j p) ≤ Real.sqrt (1/4+2*τ)+Real.sqrt τ) ∧
      Real.log (k:ℝ) ≤ C*(d:ℝ)*Real.log (Real.exp 1*(B:ℝ)/τ)

theorem entropy_factor {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Real.log (Real.exp 1*(⌈(2:ℝ)/(ε/8)⌉₊+1 : ℕ)/(ε^2/4096)) ≤
      (Real.log (73728*Real.exp 1)+3)*Real.log (Real.exp 1/ε) := by
  have hdiv : (2:ℝ)/(ε/8) = 16/ε := by ring
  have hB := Nat.ceil_lt_add_one (show 0 ≤ (2:ℝ)/(ε/8) by positivity)
  have h16 : (16:ℝ)/ε + 2 < 18/ε := by
    apply (lt_div_iff₀ hε).mpr
    rw [add_mul, div_mul_cancel₀ _ hε.ne']
    linarith
  have hB' : ((⌈(2:ℝ)/(ε/8)⌉₊+1 : ℕ) : ℝ) < 18/ε := by
    push_cast
    rw [hdiv] at hB ⊢
    linarith
  have hτ : 0 < ε^2/4096 := by positivity
  have hm := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hB'.le (Real.exp_pos 1).le) hτ.le
  have hlog := Real.log_le_log (show 0 < Real.exp 1* (↑(⌈(2:ℝ)/(ε/8)⌉₊+1 : ℕ) : ℝ)/(ε^2/4096) by positivity) hm
  have hfact : Real.exp 1*(18/ε)/(ε^2/4096) = 73728*Real.exp 1 / ε^3 := by
    field_simp
    <;> ring
  rw [hfact, Real.log_div (x := 73728*Real.exp 1) (y := ε^3) (by positivity) (by positivity), Real.log_pow] at hlog
  have hl : 0 ≤ -Real.log ε := neg_nonneg.mpr (Real.log_nonpos hε.le hε1.le)
  have hC : 0 ≤ Real.log (73728*Real.exp 1) := by
    rw [Real.log_mul (by norm_num : (73728:ℝ) ≠ 0) (Real.exp_pos 1).ne', Real.log_exp]
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 73728)]
  rw [Real.log_div (Real.exp_pos 1).ne' hε.ne', Real.log_exp]
  nlinarith [mul_nonneg hC hl]

set_option maxHeartbeats 1200000 in
theorem singleLog_of_integerCover (hInteger : IntegerCoverTarget) : SingleLogTarget := by
  obtain ⟨C,hC,hInt⟩ := hInteger
  let A : ℝ := Real.log (73728*Real.exp 1)+3
  have hA : 0 < A := by
    dsimp [A]
    rw [Real.log_mul (by norm_num : (73728:ℝ) ≠ 0) (Real.exp_pos 1).ne', Real.log_exp]
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 73728)]
  refine ⟨C*A, mul_pos hC hA, ?_⟩
  intro n hn V hV hCube γ ε hγ hγ₂ hε hε₁
  by_cases h0 : fatDim V γ = 0
  · refine ⟨1, Nat.one_pos, covers_one_of_fatDim_zero hn hV hCube hγ hε h0, ?_⟩
    simp [h0]
  let β : ℝ := ε/8
  let q : ℕ := ⌈γ/β⌉₊
  let B : ℕ := ⌈2/β⌉₊+1
  let τ : ℝ := ε^2/4096
  let W := natLift β q '' V
  have hβ : 0 < β := by dsimp [β]; positivity
  have hq : 0 < q := by
    apply Nat.pos_of_ne_zero
    intro h
    have hh : (γ/β : ℝ) ≤ (q:ℝ) := Nat.le_ceil _
    rw [h, Nat.cast_zero] at hh
    exact (not_le_of_gt (div_pos hγ hβ)) hh
  have hs : γ ≤ (q:ℝ)*β := (div_le_iff₀ hβ).mp (Nat.le_ceil _)
  have hs' : (q:ℝ)*β < γ+β := by
    have hh := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_pos hγ hβ).le) hβ
    simpa only [add_mul,div_mul_cancel₀ _ hβ.ne',one_mul] using hh
  have hB : 2 ≤ B := by
    have hh : (2:ℝ)/β ≤ ((⌈(2:ℝ)/β⌉₊ : ℕ):ℝ) := Nat.le_ceil _
    have hpos : 0 < ⌈(2:ℝ)/β⌉₊ := by
      have := (div_pos (by norm_num : (0:ℝ)<2) hβ).trans_le hh
      exact_mod_cast this
    exact Nat.succ_le_succ hpos
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ' : τ < 1/8 := by
    dsimp [τ]
    nlinarith [sq_nonneg ε, mul_pos hε (sub_pos.mpr hε₁)]
  have hι : 0 < Fintype.card (Fin n × Fin q) := by simp [Fintype.card_prod,hn,hq]
  obtain ⟨k,hk,⟨y,hy⟩,hent⟩ := hInt _ hι B (fatDim V γ) hB (Nat.pos_of_ne_zero h0) W
    (hV.image _) (by
      rintro _ ⟨v,hv,rfl⟩ p
      exact interleave_bounded hβ (hCube hv p.1).2 hq p.2.isLt)
    (fun _ _ hT => strictShatter_lift_card hq hβ hs hCube hT) τ hτ hτ'
  refine ⟨k,hk,?_,?_⟩
  · refine ⟨fun j => projectCenter β (fun i l => y j (i,l)), fun v hv => ?_⟩
    obtain ⟨j,hj⟩ := hy (natLift β q v) ⟨v,hv,rfl⟩
    have hp := pullback_at_critical_radius hn hq hγ hγ₂ hε hε₁ hs hs' v (hCube hv) (fun i l => y j (i,l)) hj
    refine ⟨j,?_⟩
    change sqEuclidean v _ < (n:ℝ)*(γ/2+ε)^2
    have he := nL2_sq (fun i => v i-projectCenter β (fun l t => y j (l,t)) i)
    have hnon := nL2_nonneg (fun i => v i-projectCenter β (fun l t => y j (l,t)) i)
    have hsqr : (nL2 (fun i => v i-projectCenter β (fun l t => y j (l,t)) i))^2 < (γ/2+ε)^2 := by
      nlinarith [mul_pos (sub_pos.mpr hp) (show 0 < γ/2+ε+nL2
        (fun i => v i-projectCenter β (fun l t => y j (l,t)) i) by positivity)]
    rw [he] at hsqr
    simp only [Fintype.card_fin] at hsqr
    exact (div_lt_iff₀ (show (0:ℝ) < n by exact_mod_cast hn)).mp hsqr |>.trans_eq (mul_comm _ _)
  · have hF : Real.log (Real.exp 1*(B:ℝ)/τ) ≤ A*Real.log (Real.exp 1/ε) := entropy_factor hε hε₁
    refine hent.trans ?_
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left hF (mul_nonneg hC.le (Nat.cast_nonneg _))

#print axioms entropy_factor
#print axioms singleLog_of_integerCover
end CriticalEntropy
