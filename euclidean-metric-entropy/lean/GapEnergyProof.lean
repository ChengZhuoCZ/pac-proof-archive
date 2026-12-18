import ShellInfrastructure
-- Source module ShellScheduleChoice

namespace CriticalEntropy

variable {R T A I : Type*} [Fintype R] [Fintype T] [Fintype I] [DecidableEq R] [DecidableEq I]

theorem uniform_shell_prefix_budget {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (d : ℕ), 0 < d →
    ∀ (P : FiniteLaw R) (K : R → FiniteLaw T)
      (row : R → A → ℕ) (test : T → Option (A × ℕ)) (sign : T → Bool)
      (shell : R → I),
      (∀ r t, 0 < (K r).w t → realizes (row r) (test t) (sign t)) →
      (∀ S : Finset (A × ℕ), StrictShatters (Set.range row) S → S.card ≤ d) →
      ∃ j : I → ℕ, ∀ i, j i < C*d ∧
        oneStepConflict (P.fiberLaw shell i) K (oppConflict row test sign) (Fin (j i)) < θ := by
  classical
  obtain ⟨C,hC,h⟩ := sauer_prefix_conflict (R := R) (T := T) (A := A) hθ
  refine ⟨C,hC,fun d hd P K row test sign shell hK hd' => ?_⟩
  choose j hj hq using fun i : I => h d hd (P.fiberLaw shell i) K row test sign hK hd'
  exact ⟨j,fun i => ⟨hj i,hq i⟩⟩

#print axioms uniform_shell_prefix_budget
end CriticalEntropy

-- Source module SauerUniform

open scoped BigOperators
namespace CriticalEntropy

/-- Deterministic Sauer bound plus the posterior-replica lower bound yields an
order-d prefix with low probability of an opposite fresh sign. -/
theorem sauer_prefix_conflict_type {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (d : ℕ), 0 < d →
    ∀ (R T A : Type) [Fintype R] [Fintype T],
    ∀ (P : FiniteLaw R) (K : R → FiniteLaw T)
      (row : R → A → ℕ) (test : T → Option (A × ℕ)) (sign : T → Bool),
      (∀ r t, 0 < (K r).w t → realizes (row r) (test t) (sign t)) →
      (∀ S : Finset (A × ℕ), StrictShatters (Set.range row) S → S.card ≤ d) →
      ∃ j < C*d, oneStepConflict P K
        (oppConflict row test sign) (Fin j) < θ := by
  classical
  obtain ⟨C,hC,hgrowth⟩ := prefix_conflict_of_pattern_bounds hθ
  refine ⟨C,hC,fun d hd R T A _ _ P K row test sign hK hdim => ?_⟩
  let n := C*d
  let W := P.observe (wordKernel (I := Fin n) K)
  let F (w : Fin n → T) := patterns (Set.range row) (fun i => test (w i))
  let b (j : ℕ) := oneStepConflict P K
    (oppConflict row test sign) (Fin j)
  let p := W.E (fun w => ((F w).card:ℝ))
  have hmask (S : Finset (Fin n)) :
      b S.card ^ (n-S.card) ≤ W.E (fun w =>
        if flipPattern (signsAt sign w) S ∈ F w then 1 else 0) := by
    let e := Equiv.sumCompl (fun i : Fin n => i ∈ S)
    have h := prefix_mask_at_split P K row test sign hK e S
      (fun x => x.2) (fun y => y.2)
    have hI : Fintype.card {i : Fin n // i ∈ S} = S.card := Fintype.card_coe S
    have hJ : Fintype.card {i : Fin n // i ∉ S} = n-S.card := by
      have hh := Fintype.card_congr e
      simp only [Fintype.card_sum,Fintype.card_fin,hI] at hh
      omega
    let q := Fintype.equivFin {i : Fin n // i ∈ S}
    have qe : {i : Fin n // i ∈ S} ≃ Fin S.card := q.trans (finCongr hI)
    dsimp only at h
    rw [oneStepConflict_reindex P K (oppConflict row test sign) qe, hJ] at h
    exact h
  have hsum := Finset.sum_le_sum (fun S (_ : S ∈ Finset.univ) => hmask S)
  have htotal := hsum.trans (E_pattern_indicator_sum W F (signsAt sign))
  have hreindex :
      (∑ S : Finset (Fin n), b S.card^(n-S.card)) =
      ∑ j ∈ Finset.range (n+1), b j^(n-j)*(n.choose j:ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to'
      (t := Finset.range (n+1))
      (fun S (_ : S ∈ Finset.univ) => Finset.mem_range.mpr (Nat.lt_succ_of_le
        (by simpa using (Finset.card_le_univ S)))) (fun j => b j^(n-j))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    change (∑ _ ∈ (Finset.univ : Finset (Finset (Fin n))).filter
      (fun S => S.card = j), b j^(n-j)) = _
    rw [show ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = j)) =
      Finset.powersetCard j (Finset.univ : Finset (Fin n)) by
        ext S
        simp]
    simp [Finset.card_powersetCard, mul_comm]
  rw [hreindex] at htotal
  have hupper : p ≤ ∑ j ∈ Finset.Iic d, (n.choose j:ℝ) := by
    calc
      p ≤ W.E (fun _ => ∑ j ∈ Finset.Iic d, (n.choose j:ℝ)) := by
        apply W.E_mono
        intro w
        have h := realized_patterns_sauer _ (fun i : Fin n => test (w i)) d hdim
        simp only [Fintype.card_fin] at h
        exact_mod_cast h
      _ = _ := W.E_const _
  exact hgrowth d hd b p htotal hupper

#print axioms sauer_prefix_conflict_type
end CriticalEntropy

-- Source module ShellScheduleUniform

namespace CriticalEntropy


theorem uniform_shell_prefix_budget_type {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (d : ℕ), 0 < d →
    ∀ (R T A I : Type) [Fintype R] [Fintype T] [Fintype I] [DecidableEq R] [DecidableEq I],
    ∀ (P : FiniteLaw R) (K : R → FiniteLaw T)
      (row : R → A → ℕ) (test : T → Option (A × ℕ)) (sign : T → Bool)
      (shell : R → I),
      (∀ r t, 0 < (K r).w t → realizes (row r) (test t) (sign t)) →
      (∀ S : Finset (A × ℕ), StrictShatters (Set.range row) S → S.card ≤ d) →
      ∃ j : I → ℕ, ∀ i, j i < C*d ∧
        oneStepConflict (P.fiberLaw shell i) K (oppConflict row test sign) (Fin (j i)) < θ := by
  classical
  obtain ⟨C,hC,h⟩ := sauer_prefix_conflict_type hθ
  refine ⟨C,hC,fun d hd R T A I _ _ _ _ _ P K row test sign shell hK hd' => ?_⟩
  choose j hj hq using fun i : I => h d hd R T A (P.fiberLaw shell i) K row test sign hK hd'
  exact ⟨j,fun i => ⟨hj i,hq i⟩⟩

#print axioms uniform_shell_prefix_budget_type
end CriticalEntropy

-- Source module MeanDriftBounds

open scoped BigOperators
namespace CriticalEntropy

variable {A R : Type*} [Fintype A] [Fintype R]

theorem bounded_mean_drift_sq (P : FiniteLaw R) (x : R → A → ℤ)
    (B : ℝ) (hB : 0 ≤ B) (u : A → ℝ)
    (hx0 : ∀ r i, 0 ≤ (x r i:ℝ)) (hx1 : ∀ r i, (x r i:ℝ) ≤ B)
    (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ B) :
    (nL2 (fun i => coordinateMean P x i-u i))^2 ≤ B^2 := by
  rw [nL2_sq]
  by_cases hC : Fintype.card A=0
  · simpa [hC] using sq_nonneg B
  have hc : (0:ℝ) < Fintype.card A := by exact_mod_cast Nat.pos_of_ne_zero hC
  apply (div_le_iff₀ hc).mpr
  calc
    _ ≤ ∑ _ : A, B^2 := by
      apply Finset.sum_le_sum
      intro i _
      have ha : 0 ≤ coordinateMean P x i := P.E_nonneg (fun r => hx0 r i)
      have hb : coordinateMean P x i ≤ B := by
        rw [← P.E_const B]
        exact P.E_mono (fun r => hx1 r i)
      have hp := mul_nonneg (show 0 ≤ B+(coordinateMean P x i-u i) by linarith [hu1 i])
        (show 0 ≤ B-(coordinateMean P x i-u i) by linarith [hu0 i])
      nlinarith only [hp]
    _ = _ := by simp [mul_comm]

#print axioms bounded_mean_drift_sq
end CriticalEntropy

-- Source module TypicalDrift

open scoped BigOperators
namespace CriticalEntropy.FiniteLaw

variable {R O : Type*} [Fintype R] [Fintype O]

theorem expected_drift_domination (P : FiniteLaw R) (K : R → FiniteLaw O) (ref : FiniteLaw O)
    {M ε C T : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (f : FiniteLaw R → ℝ)
    (hfC : ∀ Q, f Q ≤ C)
    (hfT : ∀ Q, (∀ r, Q.w r ≤ (M/ε)*P.w r) → f Q ≤ T)
    (hK : ∀ r o, (K r).w o ≤ M*ref.w o) :
    (P.observe K).E (fun o => f (P.posterior K o)) ≤ T+C*ε := by
  classical
  let L := P.observe K
  let bad := Finset.univ.filter (fun o => L.w o < ε*ref.w o)
  have hm := atypical_mass L ref hε.le
  have hE : L.E (fun o => f (P.posterior K o)) ≤
      L.E (fun o => T+C*(if o ∈ bad then 1 else 0)) := by
    apply L.E_mono_on_support
    intro o ho
    by_cases hb : o ∈ bad
    · simp only [if_pos hb,mul_one]
      exact (hfC _).trans (by linarith)
    · simp only [if_neg hb,mul_zero,add_zero]
      have ht : ε*ref.w o ≤ P.marginal K o := by
        have hn : ¬ L.w o < ε*ref.w o := fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        exact le_of_not_gt hn
      exact hfT _ (posterior_domination P K ref o hε ho ht (fun r => hK r o) hM)
  rw [L.E_add,L.E_const,L.E_smul,L.mass_indicator] at hE
  exact hE.trans (add_le_add_left (mul_le_mul_of_nonneg_left hm hC) _)

#print axioms expected_drift_domination
end CriticalEntropy.FiniteLaw

-- Source module ShellPairBudget

open scoped BigOperators
namespace CriticalEntropy

variable {R A : Type*} [Fintype R] [Fintype A]

noncomputable def rowGap (x : R → A → ℤ) (k : A → ℤ) (r : R) : ℝ :=
  (∑ i, gap (k i) (x r i))/(Fintype.card A:ℝ)

noncomputable def rowFlag (x : R → A → ℤ) (k : A → ℤ) (r s : R) : ℝ :=
  (∑ i, gap (k i) (x r i)*farFlag (x r i) (x s i))/(Fintype.card A:ℝ)

theorem rowFlag_nonneg (x : R → A → ℤ) (k : A → ℤ) (r s : R) : 0 ≤ rowFlag x k r s := by
  unfold rowFlag
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (gap_nonneg _ _) (by unfold farFlag; split <;> norm_num)

theorem rowFlag_le_rowGap (x : R → A → ℤ) (k : A → ℤ) (r s : R) :
    rowFlag x k r s ≤ rowGap x k r := by
  unfold rowFlag rowGap
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  unfold farFlag
  split <;> simp [gap_nonneg]

theorem FiniteLaw.E₂_smul {R : Type*} [Fintype R] (P : FiniteLaw R) (c : ℝ) (a : R → R → ℝ) :
    P.E₂ (fun r s => c*a r s) = c*P.E₂ a := by
  unfold FiniteLaw.E₂
  simp_rw [P.E_smul]

theorem FiniteLaw.E₂_sum {R A : Type*} [Fintype R] [Fintype A] (P : FiniteLaw R)
    (f : R → R → A → ℝ) :
    P.E₂ (fun r s => ∑ i, f r s i) = ∑ i, P.E₂ (fun r s => f r s i) := by
  unfold FiniteLaw.E₂
  simp_rw [P.E_sum]

theorem farEnergy_le_flag (P : FiniteLaw R) (x : R → A → ℤ) (k : A → ℤ) :
    farEnergy P x ≤ 6*P.E₂ (rowFlag x k) := by
  unfold farEnergy rowFlag
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset A)) =>
    coordinate_pair_bound P (fun r => x r i) (k i))
  rw [← Finset.mul_sum] at h
  have hs := div_le_div_of_nonneg_right h (show 0 ≤ (Fintype.card A:ℝ) by positivity)
  simp_rw [div_eq_mul_inv, mul_comm _ ((Fintype.card A:ℝ)⁻¹), P.E₂_smul, P.E₂_sum]
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hs

theorem base_shell_budget (P : FiniteLaw R) (x : R → A → ℤ) (k : A → ℤ) (s : ℝ)
    (hbase : ∀ r, 0 < P.w r → rowGap x k r ≤ s) :
    farEnergy P x ≤ 6*s := by
  refine (farEnergy_le_flag P x k).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  unfold FiniteLaw.E₂
  rw [← P.E_const s]
  apply P.E_mono_on_support
  intro r hr
  rw [← P.E_const s]
  exact P.E_mono (fun t => (rowFlag_le_rowGap x k r t).trans (hbase r hr))

theorem positive_shell_budget (P : FiniteLaw R) (x : R → A → ℤ) (k : A → ℤ)
    (C : R → R → ℝ) (a : ℝ) (ha : 0 < a)
    (hG : ∀ r, 0 < P.w r → a < rowGap x k r ∧ rowGap x k r ≤ 2*a)
    (hC : ∀ r s, 0 < P.w r → C r s = rowFlag x k r s/(2*rowGap x k r)) :
    farEnergy P x ≤ 24*a*P.E₂ C := by
  refine (farEnergy_le_flag P x k).trans ?_
  have h := show P.E₂ (rowFlag x k) ≤ (4*a)*P.E₂ C by
    rw [← P.E₂_smul]
    unfold FiniteLaw.E₂
    apply P.E_mono_on_support
    intro r hr
    apply P.E_mono
    intro s
    change rowFlag x k r s ≤ (4*a)*C r s
    rw [hC r s hr]
    have hg : 0 < 2*rowGap x k r := by linarith [(hG r hr).1]
    have hrat : 1 ≤ (4*a)/(2*rowGap x k r) :=
      (le_div_iff₀ hg).mpr (by linarith [(hG r hr).2])
    have hh := mul_le_mul_of_nonneg_left hrat (rowFlag_nonneg x k r s)
    rw [mul_one] at hh
    convert hh using 1 <;> ring
  linarith only [h]

#print axioms base_shell_budget
#print axioms positive_shell_budget

theorem rowGap_nonneg (x : R → A → ℤ) (k : A → ℤ) (r : R) :
    0 ≤ rowGap x k r := by
  unfold rowGap
  exact div_nonneg (Finset.sum_nonneg (fun i _ => gap_nonneg _ _)) (by positivity)

theorem rowGap_expectation (P : FiniteLaw R) (x : R → A → ℤ) (k : A → ℤ) :
    P.E (rowGap x k) = gapEnergy P x k := by
  unfold rowGap gapEnergy
  simp_rw [div_eq_mul_inv, mul_comm _ ((Fintype.card A:ℝ)⁻¹), P.E_smul, P.E_sum]

#print axioms rowGap_expectation
end CriticalEntropy

-- Source module ConditionalPairBudget

open scoped BigOperators
namespace CriticalEntropy

variable {R A T : Type*} [Fintype R] [Fintype A] [Fintype T]

theorem FiniteLaw.posterior_prior_support {R T : Type*} [Fintype R] [Fintype T]
    (P : FiniteLaw R) (K : R → FiniteLaw T) (t : T) (r : R)
    (ht : 0 < P.marginal K t) (hr : 0 < (P.posterior K t).w r) :
    0 < P.w r := by
  have h := mul_pos ht hr
  rw [P.posterior_weight_bayes K t r] at h
  by_contra! hP
  exact (not_le_of_gt h) (mul_nonpos_of_nonpos_of_nonneg hP ((K r).w_nonneg t))

theorem base_shell_expected_budget (P : FiniteLaw R) (K : R → FiniteLaw T)
    (x : R → A → ℤ) (k : A → ℤ) (s : ℝ)
    (hbase : ∀ r, 0 < P.w r → rowGap x k r ≤ s) :
    (P.observe K).E (fun t => farEnergy (P.posterior K t) x) ≤ 6*s := by
  rw [← (P.observe K).E_const (6*s)]
  apply (P.observe K).E_mono_on_support
  intro t ht
  exact base_shell_budget (P.posterior K t) x k s (fun r hr =>
    hbase r (P.posterior_prior_support K t r ht hr))

theorem positive_shell_expected_budget (P : FiniteLaw R) (K : R → FiniteLaw T)
    (x : R → A → ℤ) (k : A → ℤ) (a θ : ℝ) (ha : 0 < a) (hθ : 0 ≤ θ)
    (conflict : R → T → Bool) (j : ℕ)
    (hG : ∀ r, 0 < P.w r → a < rowGap x k r ∧ rowGap x k r ≤ 2*a)
    (hK : ∀ r y, 0 < P.w r →
      (K r).E (fun p => if conflict y p then (1:ℝ) else 0) =
        rowFlag x k r y/(2*rowGap x k r))
    (hs : oneStepConflict P K conflict (Fin j) ≤ θ) :
    (P.observe (FiniteLaw.fixedLengthKernel j K)).E
      (fun t => farEnergy (P.posterior (FiniteLaw.fixedLengthKernel j K) t) x) ≤
      24*θ*P.E (rowGap x k) := by
  let K₀ := FiniteLaw.fixedLengthKernel j K
  let L := P.observe K₀
  let C (r y : R) := (K r).E (fun p => if conflict y p then (1:ℝ) else 0)
  have hE : L.E (fun t => farEnergy (P.posterior K₀ t) x) ≤
      L.E (fun t => (24*a)*(P.posterior K₀ t).E₂ C) := by
    apply L.E_mono_on_support
    intro t ht
    exact positive_shell_budget _ x k _ a ha
      (fun r hr => hG r (P.posterior_prior_support K₀ t r ht hr))
      (fun r y hr => hK r y (P.posterior_prior_support K₀ t r ht hr))
  rw [L.E_smul] at hE
  change L.E (fun t => farEnergy (P.posterior K₀ t) x) ≤
    (24*a)*oneStepConflict P K conflict (Fin j) at hE
  refine hE.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_)
  have hm : a ≤ P.E (rowGap x k) := by
    rw [← P.E_const a]
    exact P.E_mono_on_support (fun r hr => (hG r hr).1.le)
  nlinarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ 24*θ by positivity)]

#print axioms base_shell_expected_budget
#print axioms positive_shell_expected_budget
end CriticalEntropy

-- Source module GapEnergyTarget

namespace CriticalEntropy

/-- Uniform bounded-density formulation of the gap-energy lemma. The dimension bound uses
strict signs on all tests, which is equivalent to admissible tests for bounded integer rows.
The quantified upper bound T is a supremum-free formulation of the dominated mean drift. -/
def GapEnergyTarget : Prop :=
  ∃ A C : ℝ, 0 < A ∧ 0 < C ∧
  ∀ (R I : Type) [Fintype R] [Fintype I],
    0 < Fintype.card I →
    ∀ (B d : ℕ), 2 ≤ B → 0 < d →
    ∀ (x : R → I → ℕ), (∀ r i, x r i ≤ B) →
      (∀ S : Finset (I × ℕ), StrictShatters (Set.range x) S → S.card ≤ d) →
    ∀ (P : FiniteLaw R) (u : I → ℝ) (k : I → ℤ),
      (∀ i, 0 ≤ k i ∧ k i < (B:ℤ) ∧ (k i:ℝ) ≤ u i ∧ u i ≤ (k i:ℝ)+1) →
    ∀ (ξ T : ℝ), 0 < ξ → ξ < 1 → 0 ≤ T →
      (∀ Q : FiniteLaw R,
        (∀ r, Q.w r ≤ Real.exp (A*(d:ℝ)*Real.log (Real.exp 1*(B:ℝ)/ξ))*P.w r) →
        (nL2 (fun i => coordinateMean Q (fun r i => (x r i:ℤ)) i-u i))^2 ≤ T) →
      gapEnergy P (fun r i => (x r i:ℤ)) k ≤
        (1/8)*(nL2 (fun i => u i-((k i:ℝ)+1/2)))^2+C*T+ξ

end CriticalEntropy

-- Source module AdaptiveGapKernel

open scoped BigOperators
namespace CriticalEntropy

variable {A R : Type*} [Fintype A] [Fintype R] [DecidableEq A]

abbrev SignedGapTest (A : Type*) (B : ℕ) := Option (A × Fin (B+1)) × Bool

noncomputable def adaptiveGapKernel (B : ℕ) (k : A → ℤ) (x : R → A → ℕ)
    (s : ℝ) (hA : 0 < Fintype.card A) (hs : 0 < s) (r : R) : FiniteLaw (SignedGapTest A B) := by
  classical
  exact if h : s < rowGap (fun r i => (x r i:ℤ)) k r then
    gapKernel B k (x r) (by
      unfold rowGap at h
      have hc : (0:ℝ)<Fintype.card A := by exact_mod_cast hA
      simpa only [zero_mul] using (lt_div_iff₀ hc).mp (hs.trans h))
  else FiniteLaw.point (none,true)

theorem adaptiveGapKernel_consistent (B : ℕ) (k : A → ℤ) (x : R → A → ℕ)
    (s : ℝ) (hA : 0 < Fintype.card A) (hs : 0 < s) (r : R)
    (p : SignedGapTest A B) (hp : 0 < (adaptiveGapKernel B k x s hA hs r).w p) :
    realizes (x r) (decodeGapTest p.1) p.2 := by
  classical
  unfold adaptiveGapKernel at hp
  split at hp
  · rename_i hg
    have hsG : 0 < ∑ i, gap (k i) (x r i:ℤ) := by
      have hc : (0:ℝ) < Fintype.card A := by exact_mod_cast hA
      unfold rowGap at hg
      simpa only [zero_mul] using (lt_div_iff₀ hc).mp (hs.trans hg)
    unfold gapKernel at hp
    let f := fun q : A × Bool => encodeGapTest B (chooseGapTest B (x r) q.1 q.2)
    by_cases hpre : p ∈ Set.range f
    · obtain ⟨q,rfl⟩ := hpre
      simpa only [f, chooseGapTest_encode_decode, encodeGapTest_snd] using
        gap_test_consistent B (x r) q.1 q.2
    · let Q := (gapCoord k (fun i => (x r i:ℤ)) hsG).product fairBool
      have hz := FiniteLaw.push_weight_zero_of_not_range Q f p hpre
      change 0 < (Q.push f).w p at hp
      rw [hz] at hp
      exact (lt_irrefl _ hp).elim
  · by_cases h : p = (none,true)
    · simp [h,decodeGapTest,realizes]
    · simp [FiniteLaw.point,h] at hp

theorem adaptiveGapKernel_opposite (B : ℕ) (k : A → ℤ) (x : R → A → ℕ)
    (s : ℝ) (hA : 0 < Fintype.card A) (hs : 0 < s)
    (hbound : ∀ r i, x r i ≤ B)
    (r t : R) (hr : s < rowGap (fun r i => (x r i:ℤ)) k r) :
    (adaptiveGapKernel B k x s hA hs r).E (fun p =>
      if oppConflict x (fun p : SignedGapTest A B => decodeGapTest p.1) Prod.snd t p
      then (1:ℝ) else 0) =
    rowFlag (fun r i => (x r i:ℤ)) k r t/(2*rowGap (fun r i => (x r i:ℤ)) k r) := by
  classical
  simp only [adaptiveGapKernel,dif_pos hr]
  have hf (p : SignedGapTest A B) :
      (if oppConflict x (fun p : SignedGapTest A B => decodeGapTest p.1) Prod.snd t p then (1:ℝ) else 0) =
      if realizes (x t) (decodeGapTest p.1) (!p.2) then (1:ℝ) else 0 := by
    simp only [oppConflict_spec]
  simp_rw [hf]
  rw [gapKernel_opposite _ _ _ _ _ (hbound r) (hbound t)]
  unfold rowFlag rowGap
  have hA' : (Fintype.card A:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hA)
  field_simp
  <;> ring

#print axioms adaptiveGapKernel_consistent
#print axioms adaptiveGapKernel_opposite

theorem signedGapTest_nonempty (A : Type*) [Fintype A] (B : ℕ) :
    0 < Fintype.card (SignedGapTest A B) :=
  Fintype.card_pos_iff.mpr ⟨(none,true)⟩

noncomputable def gapReference (A : Type*) [Fintype A] (B : ℕ) :
    FiniteLaw (SignedGapTest A B) :=
  FiniteLaw.refWithAtom (signedGapTest_nonempty A B) (none,true)

theorem no_false_dummy_output (B : ℕ) (x : A → ℕ) (q : A × Bool) :
    encodeGapTest B (chooseGapTest B x q.1 q.2) ≠ (none,false) := by
  intro h
  have hd := congrArg (fun p => decodeGapTest p.1) h
  change decodeGapTest (encodeGapTest B (chooseGapTest B x q.1 q.2)).1 =
    decodeGapTest (B := B) none at hd
  rw [chooseGapTest_encode_decode] at hd
  change (chooseGapTest B x q.1 q.2).1 = none at hd
  have hs := congrArg Prod.snd h
  simp only [encodeGapTest_snd] at hs
  have hg := gap_test_consistent B x q.1 q.2
  rw [hd,hs] at hg
  simp [realizes] at hg

theorem adaptiveGapKernel_reference (B : ℕ) (hB : 2 ≤ B)
    (k : A → ℤ) (x : R → A → ℕ)
    (hk : ∀ i, 0 ≤ k i ∧ k i < (B:ℤ)) (hx : ∀ r i, x r i ≤ B)
    (s : ℝ) (hA : 0 < Fintype.card A) (hs : 0 < s) (hs1 : s ≤ 1)
    (r : R) (p : SignedGapTest A B) :
    (adaptiveGapKernel B k x s hA hs r).w p ≤
      (4*(B:ℝ)^3/s)*(gapReference A B).w p := by
  classical
  let M := 4*(B:ℝ)^3/s
  let ref := gapReference A B
  have hB' : (2:ℝ) ≤ B := by exact_mod_cast hB
  have hM2 : 2 ≤ M := by
    apply (le_div_iff₀ hs).mpr
    have hp : (8:ℝ) ≤ (B:ℝ)^3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hB' 3
      norm_num at h
      exact h
    linarith
  have hM : 0 ≤ M := by linarith
  by_cases hD : p = (none,true)
  · subst p
    refine (FiniteLaw.all_weights_le_one _ _).trans ?_
    have h1 : 1 ≤ M*(1/2) := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (FiniteLaw.refWithAtom_atom _ _) hM)
  change (adaptiveGapKernel B k x s hA hs r).w p ≤ M*ref.w p
  unfold adaptiveGapKernel
  split
  · rename_i hG
    rcases p with ⟨p,b⟩
    cases p with
    | none =>
      have hb : b = false := by cases b <;> simp_all
      subst b
      unfold gapKernel
      rw [FiniteLaw.push_weight_zero_of_not_range]
      · exact mul_nonneg hM (ref.w_nonneg _)
      · rintro ⟨q,hq⟩
        exact no_false_dummy_output B (x r) q hq
    | some p =>
      obtain ⟨i,t⟩ := p
      have hc : 0 < (Fintype.card A:ℝ) := by exact_mod_cast hA
      have hBp : 0 < (B:ℝ) := by linarith
      have hGG : (Fintype.card A:ℝ)*s < ∑ i, gap (k i) (x r i:ℤ) := by
        unfold rowGap at hG
        simpa only [mul_comm] using (lt_div_iff₀ hc).mp hG
      have hgap := gap_bounded_integer (by omega : 0 < B) (hk i).1 (hk i).2
        (by positivity : 0 ≤ (x r i:ℤ)) (by exact_mod_cast hx r i)
      have hg : gap (k i) (x r i:ℤ) ≤ (B:ℝ)^2 := by nlinarith only [hgap,hBp.le]
      have hden : 0 < 2*(Fintype.card A:ℝ)*s := by positivity
      have hbound : gap (k i) (x r i:ℤ)/(2*(∑ j, gap (k j) (x r j:ℤ))) ≤
          (B:ℝ)^2/(2*(Fintype.card A:ℝ)*s) :=
        (div_le_div_of_nonneg_right hg (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j _ => gap_nonneg (k j) (x r j:ℤ))))).trans
          (div_le_div_of_nonneg_left (by positivity) hden (by linarith only [hGG]))
      have hC : 0 < (Fintype.card (SignedGapTest A B):ℝ) := by
        exact_mod_cast (signedGapTest_nonempty A B)
      calc
        _ ≤ _ := gapKernel_real_weight_le _ _ _ _ i t b
        _ ≤ _ := hbound
        _ ≤ M*((Fintype.card (SignedGapTest A B):ℝ)⁻¹/2) :=
          normal_gap_record_weight_bound hc hBp hC hs (gap_test_alphabet_bound hB hA)
        _ ≤ M*ref.w (some (i,t),b) :=
          mul_le_mul_of_nonneg_left (FiniteLaw.refWithAtom_all _ _ _) hM
  · have hz : (FiniteLaw.point (none,true) : FiniteLaw (SignedGapTest A B)).w p=0 := by
      simp [FiniteLaw.point,hD]
    rw [hz]
    exact mul_nonneg hM (ref.w_nonneg _)

#print axioms adaptiveGapKernel_reference
end CriticalEntropy

-- Source module GapProof

open scoped BigOperators
namespace CriticalEntropy

theorem gap_energy_bound : GapEnergyTarget := by
  classical
  let H : ℝ := 25+128/(1/16:ℝ)
  let θ : ℝ := 1/(48*H)
  let δ : ℝ := 1/(14*H)
  have hH : 0 < H := by norm_num [H]
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by norm_num [δ,H]
  obtain ⟨D,hD,hPrefix⟩ := uniform_shell_prefix_budget_type hθ
  obtain ⟨A,hA,hDensity⟩ := shell_density_budget δ hδ hδ1 D
  refine ⟨A,2*H,hA,by positivity,?_⟩
  intro R I _ _ hm B d hB hd x hx hdim P u k hk ξ T hξ hξ1 hT hdom
  let s : ℝ := δ*ξ
  have hs : 0 < s := mul_pos hδ hξ
  have hs1 : s ≤ 1 := by
    dsimp [s]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hδ1) hξ.le,hξ1]
  have hB' : (2:ℝ) ≤ B := by exact_mod_cast hB
  have hBp : (0:ℝ)<B := by linarith
  let X : R → I → ℤ := fun r i => x r i
  let G := rowGap X k
  have hG r : G r < (B:ℝ)^2 :=
    point_gap_average_bounded hm (by omega) (fun i => (hk i).1)
      (fun i => (hk i).2.1) (fun i => by positivity)
      (fun i => by dsimp [X]; exact_mod_cast hx r i)
  let m := ⌈(B:ℝ)^2/s⌉₊
  let shell (r : R) : Fin (m+1) :=
    ⟨dyadicShell (G r) s hs, Nat.lt_succ_of_le (dyadicShell_polynomial_bound hs hBp.le (hG r).le)⟩
  let K := adaptiveGapKernel B k x s hm hs
  let conflict := oppConflict x (fun p : SignedGapTest I B => decodeGapTest p.1) Prod.snd
  obtain ⟨j,hj⟩ := hPrefix d hd R (SignedGapTest I B) I (Fin (m+1)) P K x _ Prod.snd shell
    (fun r p hp => adaptiveGapKernel_consistent B k x s hm hs r p hp) hdim
  let K₀ := FiniteLaw.recordKernel shell j K
  have hJ :
      (P.observe K₀).E (fun w => farEnergy (P.posterior K₀ w) X) ≤
      24*θ*gapEnergy P X k+6*s := by
    rw [← rowGap_expectation]
    apply P.scheduled_expectation_budget shell j K (fun Q => farEnergy Q X) G (24*θ) (6*s)
    intro i hi
    have hsupport (r : R) (hr : 0 < (P.fiberLaw shell i).w r) :
        dyadicShell (G r) s hs = i.val :=
      congrArg Fin.val (P.fiberLaw_support shell i hi r hr)
    by_cases hz : i.val = 0
    · have hbase : ∀ r, 0 < (P.fiberLaw shell i).w r → G r ≤ s := fun r hr =>
        (dyadicShell_zero_iff hs).mp ((hsupport r hr).trans hz)
      have h0 := base_shell_expected_budget (P.fiberLaw shell i)
        (FiniteLaw.fixedLengthKernel (j i) K) X k s hbase
      refine h0.trans ?_
      have hpos := (P.fiberLaw shell i).E_nonneg (rowGap_nonneg X k)
      linarith only [mul_nonneg (show 0 ≤ 24*θ by positivity) hpos]
    · obtain ⟨l,hl⟩ : ∃ l : ℕ, i.val=l+1 := ⟨i.val-1,by omega⟩
      let a : ℝ := (2:ℝ)^l*s
      have ha : 0 < a := by dsimp [a]; positivity
      have hpos r hr : a < G r ∧ G r ≤ 2*a :=
        dyadicShell_succ_bounds hs ((hsupport r hr).trans hl)
      have hsa : s ≤ a := by
        dsimp [a]
        exact (by simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ)≤2)) hs.le)
      have hh := positive_shell_expected_budget (P.fiberLaw shell i) K X k a θ ha hθ.le
        conflict (j i) hpos (fun r t hr =>
          adaptiveGapKernel_opposite B k x s hm hs hx r t (hsa.trans_lt (hpos r hr).1))
        (hj i).2.le
      exact hh.trans (le_add_of_nonneg_right (by positivity))
  let ref := gapReference I B
  have hmFin : 0 < Fintype.card (Fin (m+1)) := by simp
  let ref₀ := FiniteLaw.recordReference hmFin j ref
  let M : ℝ := 4*(B:ℝ)^3/s
  let N : ℝ := (m+1:ℕ)
  let ε := s/(B:ℝ)^2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hM : 1 ≤ M := by
    apply (le_div_iff₀ hs).mpr
    have hp : (8:ℝ) ≤ (B:ℝ)^3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hB' 3
      norm_num at h
      exact h
    linarith
  have hK0 : ∀ r w, (K₀ r).w w ≤ (N*M^(D*d))*ref₀.w w := by
    intro r w
    simpa only [K₀,N,ref₀,Fintype.card_fin] using
      FiniteLaw.record_domination_bound hmFin shell j K ref hM (D*d)
        (fun i => (hj i).1.le) (fun r p => adaptiveGapKernel_reference B hB k x
          (fun i => ⟨(hk i).1,(hk i).2.1⟩) hx s hm hs hs1 r p) r w
  have hDense : (N*M^(D*d))/ε ≤ Real.exp (A*(d:ℝ)*Real.log (Real.exp 1*(B:ℝ)/ξ)) := by
    have hh := hDensity (B:ℝ) ξ hB' hξ hξ1 d hd
    have he : (N*M^(D*d))/ε = ((B:ℝ)^2/s)*N*M^(D*d) := by
      dsimp [ε]
      field_simp
      <;> ring
    rw [he]
    exact hh
  let drift (Q : FiniteLaw R) := (nL2 (fun i => coordinateMean Q X i-u i))^2
  have hDr : (P.observe K₀).E (fun w => drift (P.posterior K₀ w)) ≤ T+s := by
    have hh := P.expected_drift_domination K₀ ref₀ (M := N*M^(D*d))
      (ε := ε) (C := (B:ℝ)^2) (T := T)
      (by positivity) hε (by positivity) hT drift
      (fun Q => bounded_mean_drift_sq Q X (B:ℝ) hBp.le u
        (fun r i => by positivity) (fun r i => by dsimp [X]; exact_mod_cast hx r i)
        (fun i => le_trans (by exact_mod_cast (hk i).1) (hk i).2.2.1)
        (fun i => (hk i).2.2.2.trans (by exact_mod_cast (show k i+1 ≤ (B:ℤ) by have hi := (hk i).2.1; omega))))
      (fun Q hQ => hdom Q (fun r => (hQ r).trans
        (mul_le_mul_of_nonneg_right hDense (P.w_nonneg r)))) hK0
    have he : (B:ℝ)^2*ε=s := by dsimp [ε]; field_simp
    simpa [he] using hh
  have hsconst : 14*(25+128/(1/16:ℝ))*s ≤ ξ := by
    dsimp [s,δ,H]
    norm_num <;> linarith
  have hθconst : 24*(25+128/(1/16:ℝ))*θ ≤ 1/2 := by norm_num [θ,H]
  exact aggregated_gap_from_shell_budgets P K₀ X k u
    (fun i => (hk i).2.2.1) (fun i => (hk i).2.2.2)
    θ s ξ T hθconst hsconst hJ hDr

#print axioms gap_energy_bound
end CriticalEntropy
