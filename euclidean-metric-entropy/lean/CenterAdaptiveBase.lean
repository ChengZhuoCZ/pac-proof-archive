import CenterGeometryCore
import ShellInfrastructure

-- Source: CenterBudget

namespace CenterCount

/-- Fractional shrinkage purchases one more sign disclosure under the
logarithmic admissibility budget. -/
theorem budget_growth_of_fraction {M l l' Ch ρ : ℝ} (hM : 0 < M) (hl : 0 < l)
    (hl' : 0 < l') (hCh : 0 ≤ Ch) (hr : 0 < ρ)
    (hfrac : l' ≤ ρ * l) (hpay : 1 ≤ Ch * Real.log (1 / ρ)) :
    Ch * Real.log (M / l) + 1 ≤ Ch * Real.log (M / l') := by
  have hrat : 1 / ρ ≤ l / l' := by
    apply (div_le_div_iff₀ hr hl').mpr
    simpa [mul_comm] using hfrac
  have hlog := Real.log_le_log (by positivity : 0 < 1 / ρ) hrat
  have hp := hpay.trans (mul_le_mul_of_nonneg_left hlog hCh)
  rw [Real.log_div hl.ne' hl'.ne'] at hp
  rw [Real.log_div hM.ne' hl.ne', Real.log_div hM.ne' hl'.ne']
  linarith only [hp, show Ch * (Real.log l - Real.log l') =
    Ch * Real.log l - Ch * Real.log l' by ring]

theorem exists_pay_for_fraction {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ Ch : ℝ, 1 ≤ Ch ∧ 1 ≤ Ch * Real.log (1 / ρ) := by
  have hl : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr (by linarith))
  refine ⟨max 1 (Real.log (1/ρ))⁻¹, le_max_left _ _, ?_⟩
  calc
    _ = (Real.log (1/ρ))⁻¹ * Real.log (1/ρ) := by rw [inv_mul_cancel₀ hl.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hl.le

end CenterCount
#print axioms CenterCount.budget_growth_of_fraction
#print axioms CenterCount.exists_pay_for_fraction

-- Source: CenterInduction

namespace CenterCount

/-- The contradiction in the minimal-counterexample induction, accepting
certificates for balanced and unbalanced splits. The positive number (g)
is the gain in the small dyadic bucket case. -/
theorem induction_from_certificates {State : Type*}
    (size : State → ℕ) (F goal : State → ℝ)
    (initial : ∀ a, size a ≤ 1 → goal a ≤ F a)
    (cert : ∀ a, 1 < size a → F a < goal a →
      (∀ b, size b < size a → goal b ≤ F b) →
      (∃ b c, size b < size a ∧ size c < size a ∧
        (3/2) * goal a ≤ goal b + goal c ∧ F b + F c ≤ (5/4) * F a ∧ 0 ≤ F a) ∨
      (∃ (b c : State) (g : ℝ), size b < size a ∧ size c < size a ∧
        0 < g ∧ goal a + g ≤ goal b + goal c ∧ F b + F c ≤ F a + (3/4) * g)) :
    ∀ a, goal a ≤ F a := by
  suffices H : ∀ n : ℕ, ∀ a, size a = n → goal a ≤ F a from
    fun a => H (size a) a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a ha
    by_contra! hf
    by_cases hsmall : size a ≤ 1
    · exact (not_le_of_gt hf) (initial a hsmall)
    have hs : ∀ b, size b < size a → goal b ≤ F b := by
      intro b hb
      exact ih (size b) (ha ▸ hb) b rfl
    rcases cert a (by omega) hf hs with H | H
    · obtain ⟨b,c,hb,hc,hl,hu,hf0⟩ := H
      linarith [hs b hb, hs c hc]
    · obtain ⟨b,c,g,hb,hc,hg,hl,hu⟩ := H
      linarith [hs b hb, hs c hc]

end CenterCount
#print axioms CenterCount.induction_from_certificates

-- Source: CenterExtractAverage

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

theorem exists_le_of_expectation {T : Type*} [Fintype T]
    (P : FiniteLaw T) (f : T → ℝ) (a : ℝ) (h : P.E f ≤ a) :
    ∃ t, f t ≤ a := by
  classical
  by_contra! hh
  obtain ⟨t, ht⟩ : ∃ t, 0 < P.w t := by
    by_contra! hz
    have hz' : ∀ t, P.w t = 0 := fun t => le_antisymm (hz t) (P.w_nonneg t)
    have hw := P.w_sum
    simp [hz'] at hw
  have hx : P.E (fun _ => a) < P.E f := by
    unfold FiniteLaw.E
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (hh i).le (P.w_nonneg i)
    · exact ⟨t, Finset.mem_univ t, mul_lt_mul_of_pos_left (hh t) ht⟩
  exact not_lt_of_ge h ((P.E_const a) ▸ hx)

end CenterCount
#print axioms CenterCount.exists_le_of_expectation

-- Source: CenterInductionState

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

structure InductionState
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) (M : ℕ) (Ch : ℝ) where
  H : Finset I
  history : I → List (Test m B × Bool)
  admissible : IsAdmissible x P M Ch H history

noncomputable def statePotential
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    {x : Row → Fin m → ℕ} {P : I → FiniteLaw Row} {M : ℕ} {Ch : ℝ}
    (c : I → Fin m → Fin B) (k q : ℕ) (s : InductionState (B := B) x P M Ch) : ℝ :=
  potential x P s.H (fun h => historyEvent x (s.history h)) (varyingTests c s.H) k q

theorem state_length_le
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    {x : Row → Fin m → ℕ} {P : I → FiniteLaw Row} {M : ℕ} {Ch : ℝ}
    (s : InductionState (B := B) x P M Ch) (hM : 0 < M) (hCh : 0 ≤ Ch)
    {k : ℕ} (hk : Ch * Real.log M ≤ (k : ℝ)) :
    ∀ i ∈ s.H, (s.history i).length ≤ k := by
  have hs : (1 : ℝ) ≤ s.H.card := by
    exact_mod_cast (show 1 ≤ s.H.card from Finset.card_pos.mpr s.admissible.1)
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hrat : (M : ℝ) / s.H.card ≤ M := by
    apply (div_le_iff₀ (show (0 : ℝ) < s.H.card by linarith)).mpr
    simpa using mul_le_mul_of_nonneg_left hs hm.le
  have hl := Real.log_le_log (show 0 < (M : ℝ)/s.H.card by positivity) hrat
  have hbudget := (mul_le_mul_of_nonneg_left hl hCh).trans hk
  intro i hi
  exact_mod_cast (s.admissible.2 i hi).1.trans hbudget

theorem state_potential_one
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    {x : Row → Fin m → ℕ} {P : I → FiniteLaw Row} {M : ℕ} {Ch : ℝ}
    (c : I → Fin m → Fin B) (k q : ℕ) (s : InductionState (B := B) x P M Ch)
    (hM : 0 < M) (hCh : 0 ≤ Ch) (hk : Ch * Real.log M ≤ (k : ℝ)) :
    1 ≤ statePotential c k q s := by
  obtain ⟨h,hh⟩ := s.admissible.1
  exact potential_ge_one x P k q hh
    (history_lower_budget (s.admissible.2 h hh).2 (state_length_le s hM hCh hk h hh))

noncomputable def InductionState.restrict
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    {x : Row → Fin m → ℕ} {P : I → FiniteLaw Row} {M : ℕ} {Ch : ℝ}
    (s : InductionState (B := B) x P M Ch) (hM : 0 < M) (hCh : 0 ≤ Ch)
    (H' : Finset I) (hn : H'.Nonempty) (hsub : H' ⊆ s.H) :
    InductionState (B := B) x P M Ch :=
  ⟨H',s.history,admissible_restrict x P M hM hCh s.admissible hn hsub⟩

noncomputable def InductionState.extend
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    {x : Row → Fin m → ℕ} {P : I → FiniteLaw Row} {M : ℕ} {Ch : ℝ}
    (s : InductionState (B := B) x P M Ch)
    (H' : Finset I) (hn : H'.Nonempty) (hsub : H' ⊆ s.H)
    (hcost : Ch * Real.log ((M : ℝ) / s.H.card) + 1 ≤ Ch * Real.log ((M : ℝ) / H'.card))
    (a : Test m B × Bool)
    (hprob : ∀ i ∈ H', weightMass (P i) (historyEvent x (s.history i)) / 8 ≤
      weightMass (P i) (historyEvent x (a :: s.history i))) :
    InductionState (B := B) x P M Ch :=
  ⟨H',fun i => a :: s.history i, admissible_extend x P M s.admissible hn hsub hcost a hprob⟩

end CenterCount
#print axioms CenterCount.state_length_le
#print axioms CenterCount.state_potential_one

-- Source: CenterInductionAssembly

namespace CenterCount
open CriticalEntropy

theorem posPow_mono_base {a b α : ℝ} (ha : 0 < a) (h : a ≤ b) (hα : 0 ≤ α) :
    posPow a α ≤ posPow b α := by
  unfold posPow
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.log_le_log ha h) hα)

theorem expected_certificate {State T : Type*} [Fintype T]
    (size : State → ℕ) (F goal : State → ℝ) (s : State)
    (Q : FiniteLaw T) (b c : T → State) (g : ℝ) (hg : 0 < g)
    (hb : ∀ t, size (b t) < size s) (hc : ∀ t, size (c t) < size s)
    (hl : ∀ t, goal s + g ≤ goal (b t) + goal (c t))
    (hE : Q.E (fun t => F (b t) + F (c t)) ≤ F s + (3/4)*g) :
    ∃ (b' c' : State) (g' : ℝ), size b' < size s ∧ size c' < size s ∧
        0 < g' ∧ goal s+g' ≤ goal b'+goal c' ∧ F b'+F c' ≤ F s+(3/4)*g' := by
  obtain ⟨t,ht⟩ := exists_le_of_expectation Q (fun t => F (b t) + F (c t)) _ hE
  exact ⟨b t,c t,g,hb t,hc t,hg,hl t,ht⟩

theorem state_potential_base
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    {x : Row → Fin m → ℕ} {P : I → FiniteLaw Row} {M : ℕ} {Ch : ℝ}
    (c : I → Fin m → Fin B) (k q : ℕ) (s : InductionState (B := B) x P M Ch)
    (hM : 0 < M) (hCh : 0 ≤ Ch) (hk : Ch * Real.log M ≤ (k : ℝ)) (α : ℝ)
    (hs : s.H.card ≤ 1) :
    posPow (s.H.card : ℝ) α ≤ statePotential c k q s := by
  have hs' : 1 ≤ s.H.card := Finset.card_pos.mpr s.admissible.1
  have hs₁ : s.H.card = 1 := le_antisymm hs hs'
  simpa [hs₁, posPow] using state_potential_one c k q s hM hCh hk

end CenterCount
#print axioms CenterCount.posPow_mono_base
#print axioms CenterCount.expected_certificate
#print axioms CenterCount.state_potential_base

-- Source: CenterProfileSign

namespace CenterCount
open CriticalEntropy

open scoped Classical in
theorem profile_margin_positive {Row : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (c : Fin m → Fin B) (P : FiniteLaw Row) (E : Finset Row)
    (δ σ : ℝ) {e : Fin m → ℝ} (hp : IsErrorProfile x c P E δ σ e)
    (j : Test m B) {r : ℝ} (hr : 0 < r)
    (hmargin : r/8 ≤ centerVal c j.1 - (j.2.val.val : ℝ)) (he : e j.1 ≤ r/16) :
    weightMass P (E ∩ signedEvent x {(j,true)}) ≥ weightMass P E / 8 := by
  have hpos : (j.2.val.val : ℝ) < centerVal c j.1 := by linarith
  have hstrict : e j.1 < |centerVal c j.1 - (j.2.val.val : ℝ)| := by
    rw [abs_of_pos (sub_pos.mpr hpos)]
    linarith
  have h := hp.2.2 j hstrict
  simpa [hpos] using h

open scoped Classical in
theorem profile_margin_negative {Row : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (c : Fin m → Fin B) (P : FiniteLaw Row) (E : Finset Row)
    (δ σ : ℝ) {e : Fin m → ℝ} (hp : IsErrorProfile x c P E δ σ e)
    (j : Test m B) {r : ℝ} (hr : 0 < r)
    (hmargin : r/8 ≤ (j.2.val.val : ℝ) - centerVal c j.1) (he : e j.1 ≤ r/16) :
    weightMass P (E ∩ signedEvent x {(j,false)}) ≥ weightMass P E / 8 := by
  have hneg : centerVal c j.1 < (j.2.val.val : ℝ) := by linarith
  have hstrict : e j.1 < |centerVal c j.1 - (j.2.val.val : ℝ)| := by
    rw [abs_of_neg (sub_neg.mpr hneg)]
    linarith
  have h := hp.2.2 j hstrict
  simpa [not_lt_of_ge hneg.le] using h

end CenterCount
#print axioms CenterCount.profile_margin_positive
#print axioms CenterCount.profile_margin_negative

-- Source: CenterChildState

namespace CenterCount
open CriticalEntropy

theorem singleton_union_eq_insert {T : Type*} [DecidableEq T] (a : T) (S : Finset T) :
    {a} ∪ S = insert a S := by
  ext t
  simp

open scoped Classical in
theorem history_append_event {Row : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (E : List (Test m B × Bool)) (j : Test m B) (s : Bool) :
    historyEvent x ((j,s)::E) = historyEvent x E ∩ signedEvent x {(j,s)} := by
  classical
  simp only [historyEvent, List.toFinset_cons]
  rw [← singleton_union_eq_insert, signedEvent_union, Finset.inter_comm]

theorem center_constant_sign_varying_exclusion
    {I : Type*} {m B : ℕ} (c : I → Fin m → Fin B)
    {H H' : Finset I} (hH : H' ⊆ H) (j : Test m B) (s : Bool)
    (h : ∀ h ∈ H', 0 ≤ if s then centerVal (c h) j.1 - (j.2.val.val : ℝ)
                              else (j.2.val.val : ℝ) - centerVal (c h) j.1) :
    varyingTests c H' ⊆ (varyingTests c H).erase j := by
  classical
  have hno : j ∉ varyingTests c H' := by
    apply varyingTests_excluded_of_constant c H' j
    cases s
    · right
      intro i hi
      have hh := h i hi
      simp only [Bool.false_eq_true, if_false] at hh
      linarith
    · left
      intro i hi
      have hh := h i hi
      simp only [if_true] at hh
      linarith
  intro a ha
  exact Finset.mem_erase.mpr ⟨fun he => hno (he ▸ ha),varyingTests_mono c hH ha⟩

theorem extending_child_from_profile
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    {x : Row → Fin m → ℕ} {P : I → FiniteLaw Row} {M : ℕ} {Ch : ℝ}
    (p : InductionState (B := B) x P M Ch) (c : I → Fin m → Fin B)
    (G : Finset I) (hG : G.Nonempty) (hsub : G ⊆ p.H)
    (hM : 0 < M) (hCh : 0 ≤ Ch)
    (ρ : ℝ) (hρ : 0 < ρ) (hsize : (G.card : ℝ) ≤ ρ*p.H.card)
    (hbudget : 1 ≤ Ch*Real.log (1/ρ))
    (j : Test m B) (s : Bool) (r δ σ : ℝ) (hr : 0 < r)
    (profile : I → Fin m → ℝ)
    (hprofile : ∀ h ∈ G, IsErrorProfile x (c h) (P h)
      (historyEvent x (p.history h)) δ σ (profile h))
    (hmarg : ∀ h ∈ G, r/8 ≤ if s then centerVal (c h) j.1 - (j.2.val.val : ℝ)
                              else (j.2.val.val : ℝ) - centerVal (c h) j.1)
    (hErr : ∀ h ∈ G, profile h j.1 ≤ r/16) :
    ∃ q : InductionState (B := B) x P M Ch,
      q.H = G ∧ (∀ i, q.history i = (j,s)::p.history i) ∧
      varyingTests c q.H ⊆ (varyingTests c p.H).erase j := by
  classical
  have hGp : (0 : ℝ) < G.card := by exact_mod_cast Finset.card_pos.mpr hG
  have hHp : (0 : ℝ) < p.H.card := by exact_mod_cast Finset.card_pos.mpr p.admissible.1
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hcost := budget_growth_of_fraction hMp hHp hGp hCh hρ hsize hbudget
  have hprob (h) (hh : h ∈ G) :
      weightMass (P h) (historyEvent x (p.history h))/8 ≤
        weightMass (P h) (historyEvent x ((j,s)::p.history h)) := by
    rw [history_append_event]
    cases s
    · exact profile_margin_negative x (c h) (P h) (historyEvent x (p.history h)) δ σ
        (hprofile h hh) j hr (by simpa using hmarg h hh) (hErr h hh)
    · exact profile_margin_positive x (c h) (P h) (historyEvent x (p.history h)) δ σ
        (hprofile h hh) j hr (by simpa using hmarg h hh) (hErr h hh)
  refine ⟨p.extend G hG hsub hcost (j,s) hprob,rfl,fun _ => rfl,?_⟩
  apply center_constant_sign_varying_exclusion c hsub j s
  intro h hh
  exact (show 0 ≤ r/8 by linarith).trans (hmarg h hh)

theorem history_append_narrows {Row : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (E : List (Test m B × Bool)) (j : Test m B) (s : Bool) :
    historyEvent x ((j,s)::E) ⊆ historyEvent x E := by
  classical
  rw [history_append_event]
  exact Finset.inter_subset_left

theorem history_append_realizes {Row : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (E : List (Test m B × Bool)) (j : Test m B) (s : Bool)
    {r : Row} (h : r ∈ historyEvent x ((j,s)::E)) : strictTest x j s r := by
  classical
  rw [history_append_event] at h
  have hh := (signedEvent_mem x _ r).mp (Finset.mem_inter.mp h).2
  exact hh (j,s) (Finset.mem_singleton_self _)

end CenterCount
#print axioms CenterCount.history_append_event
#print axioms CenterCount.center_constant_sign_varying_exclusion
#print axioms CenterCount.extending_child_from_profile

#print axioms CenterCount.history_append_narrows
#print axioms CenterCount.history_append_realizes

-- Source: CenterWitnessProfiles

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

open scoped Classical in
theorem witness_history_budget {Row : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (history : List (Test m B × Bool))
    (S : Finset (Test m B)) (b : Test m B → Bool) :
    ∃ A : Finset (Test m B × Bool), A.card ≤ history.length + S.card ∧
      signedEvent x A = historyEvent x history ∩ patternEvent x S b := by
  classical
  refine ⟨history.toFinset ∪ S.image (fun j => (j,b j)), ?_, ?_⟩
  · exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (List.toFinset_card_le _) Finset.card_image_le)
  · exact signedEvent_union x _ _

open scoped Classical in
theorem witness_error_profile {Row : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : FiniteLaw Row) (c : Fin m → Fin B)
    (δ σ : ℝ) (k : ℕ) (history : List (Test m B × Bool))
    (S : Finset (Test m B)) (b : Test m B → Bool)
    (hk : history.length ≤ k) (hS : S.card ≤ k)
    (hm : ((8 : ℝ)^(k+S.card))⁻¹ ≤ weightMass P (historyEvent x history ∩ patternEvent x S b))
    (hprof : ∀ A : Finset (Test m B × Bool), A.card ≤ 2*k →
      ((8 : ℝ)^(2*k))⁻¹ ≤ weightMass P (signedEvent x A) →
      ∃ e, IsErrorProfile x c P (signedEvent x A) δ σ e) :
    ∃ e, IsErrorProfile x c P (historyEvent x history ∩ patternEvent x S b) δ σ e := by
  classical
  obtain ⟨A,hA,hEq⟩ := witness_history_budget x history S b
  have hA' : A.card ≤ 2*k := by omega
  have hσ : ((8 : ℝ)^(2*k))⁻¹ ≤ ((8 : ℝ)^(k+S.card))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [← hEq]
  apply hprof A hA'
  rw [hEq]
  exact hσ.trans hm

end CenterCount
#print axioms CenterCount.witness_history_budget
#print axioms CenterCount.witness_error_profile

-- Source: CenterStateProfiles

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

theorem state_history_profile {Row I : Type*} [Fintype Row] {m B : ℕ}
    {x : Row → Fin m → ℕ} {P : I → FiniteLaw Row} {M : ℕ} {Ch : ℝ}
    (c : I → Fin m → Fin B) (s : InductionState (B := B) x P M Ch)
    (hM : 0 < M) (hCh : 0 ≤ Ch) {k : ℕ} (hk : Ch * Real.log M ≤ (k : ℝ))
    (δ σ : ℝ) (hTable : ∀ (h : I) (A : Finset (Test m B × Bool)), A.card ≤ 2*k →
      let E := signedEvent x A
      ((8 : ℝ)^(2*k))⁻¹ ≤ weightMass (P h) E → ∃ e, IsErrorProfile x (c h) (P h) E δ σ e) :
    ∀ h ∈ s.H, ∃ e, IsErrorProfile x (c h) (P h) (historyEvent x (s.history h)) δ σ e := by
  classical
  intro h hh
  have hlen := state_length_le s hM hCh hk h hh
  have hm := history_lower_budget (s.admissible.2 h hh).2 hlen
  have hm' : ((8 : ℝ)^(2*k))⁻¹ ≤ ((8 : ℝ)^k)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hcard : (s.history h).toFinset.card ≤ 2*k :=
    (List.toFinset_card_le _).trans (hlen.trans (by omega))
  exact hTable h (s.history h).toFinset hcard (hm'.trans hm)

open scoped Classical in
theorem state_preselected_witness_profile {Row I : Type*} [Fintype Row] {m B : ℕ}
    {x : Row → Fin m → ℕ} {P : I → FiniteLaw Row} {M : ℕ} {Ch : ℝ}
    (c : I → Fin m → Fin B) (s : InductionState (B := B) x P M Ch)
    (hM : 0 < M) (hCh : 0 ≤ Ch) {k : ℕ} (hk : Ch * Real.log M ≤ (k : ℝ))
    (δ σ : ℝ) (hTable : ∀ (h : I) (A : Finset (Test m B × Bool)), A.card ≤ 2*k →
      let E := signedEvent x A
      ((8 : ℝ)^(2*k))⁻¹ ≤ weightMass (P h) E → ∃ e, IsErrorProfile x (c h) (P h) E δ σ e)
    {h : I} (hh : h ∈ s.H) (S : Finset (Test m B)) (b : Test m B → Bool)
    (hS : S.card < k)
    (hp : ((8 : ℝ)^(k+S.card))⁻¹ ≤
      weightMass (P h) (historyEvent x (s.history h) ∩ patternEvent x S b)) :
    ∃ e, IsErrorProfile x (c h) (P h) (historyEvent x (s.history h) ∩ patternEvent x S b) δ σ e :=
  witness_error_profile x (P h) (c h) δ σ k (s.history h) S b
    (state_length_le s hM hCh hk h hh) hS.le hp (hTable h)

end CenterCount
#print axioms CenterCount.state_history_profile
#print axioms CenterCount.state_preselected_witness_profile

-- Source: CenterSmallBucketPowers

namespace CenterCount

theorem posPow_div_exp (t a b : ℝ) :
    posPow t a / posPow t b = posPow t (a-b) := by
  unfold posPow
  rw [← Real.exp_sub]
  congr 1
  ring

theorem posPow_one {t : ℝ} (ht : 0 < t) : posPow t 1 = t := by
  unfold posPow
  rw [one_mul, Real.exp_log ht]

theorem posPow_half_div {t : ℝ} (ht : 0 < t) :
    t / posPow t (1/2) = posPow t (1/2) := by
  calc
    _ = posPow t 1 / posPow t (1/2) :=
      congrArg (fun z => z / posPow t (1/2)) (posPow_one ht).symm
    _ = _ := by rw [posPow_div_exp]; norm_num

theorem small_bucket_absorptions {A t t₀ α : ℝ}
    (hA : 0 ≤ A) (ht : 0 < t) (htt : t ≤ t₀) (ht₀ : t₀ ≤ 1)
    (hα : α ≤ 1/4)
    (h₁ : 2*A*posPow t₀ (3/4) ≤ 1/4)
    (h₂ : 2*A*posPow t₀ (1/2) ≤ 1/2)
    (h₃ : (4*A+2)*posPow t₀ (1/4) ≤ 1/8) :
    2*A*t ≤ posPow t α/4 ∧
    2*A*posPow t (1/2) ≤ 1/2 ∧
    (4*A+2)*posPow t (1/2) ≤ (1/8)*posPow t α := by
  have ht₁ : t ≤ 1 := htt.trans ht₀
  have hpow : 0 < posPow t α := by unfold posPow; positivity
  have htime : t/posPow t α = posPow t (1-α) := by
    calc
      _ = posPow t 1 / posPow t α := congrArg (fun z => z / posPow t α) (posPow_one ht).symm
      _ = _ := posPow_div_exp t 1 α
  have hx := posPow_mono_exp ht ht₁ (show (3/4 : ℝ) ≤ 1-α by linarith)
  have hxx := posPow_mono_base ht htt (by norm_num : (0 : ℝ) ≤ 3/4)
  have hQuarter : 2*A * posPow t (1-α) ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left (hx.trans hxx) (by positivity)).trans h₁
  have hMid : 2*A*posPow t (1/2) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (posPow_mono_base ht htt (by norm_num : (0:ℝ)≤1/2))
      (by positivity)).trans h₂
  have hy := posPow_mono_exp ht ht₁ (show (1/4 : ℝ) ≤ 1/2-α by linarith)
  have hyy := posPow_mono_base ht htt (by norm_num : (0 : ℝ) ≤ 1/4)
  have hLog : (4*A+2) * posPow t (1/2-α) ≤ 1/8 :=
    (mul_le_mul_of_nonneg_left (hy.trans hyy) (by positivity)).trans h₃
  refine ⟨?_,hMid,?_⟩
  · rw [← htime, ← mul_div_assoc] at hQuarter
    have h := (div_le_iff₀ hpow).mp hQuarter
    linarith
  · rw [← posPow_div_exp, ← mul_div_assoc] at hLog
    exact (div_le_iff₀ hpow).mp hLog

end CenterCount
#print axioms CenterCount.small_bucket_absorptions

-- Source: CenterTailAbsorb

namespace CenterCount

theorem truncate_tail_absorb {M Ch c α l t : ℝ} {k : ℕ}
    (hM : 1 ≤ M) (hc : 0 < c) (hlarge : 16/c ≤ M)
    (hk : Ch * Real.log M ≤ (k : ℝ)) (hCh : 2 ≤ Ch*Real.log 2)
    (hα : 0 < α) (hα' : α ≤ 1) (hl : 1 ≤ l)
    (ht : 1/(2*M) < t) :
    2*((1:ℝ)/2)^k < c/4 * posPow l α * posPow t α := by
  have hMp : 0 < M := by linarith
  have hd : 0 < 2*M := by positivity
  have hlogM := Real.log_nonneg hM
  have hk₂ := mul_le_mul_of_nonneg_right hk (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have hCh' := mul_le_mul_of_nonneg_right hCh hlogM
  have hPower : ((1:ℝ)/2)^k ≤ Real.exp (-2*Real.log M) := by
    rw [show (1/2:ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]; norm_num, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by nlinarith only [hk₂,hCh'])
  have hm : 2*Real.exp (-2*Real.log M) ≤ (c/4)*(1/(2*M)) := by
    rw [show -2*Real.log M = -((2:ℕ)*Real.log M) by norm_num,Real.exp_neg,Real.exp_nat_mul,Real.exp_log hMp]
    have h := (div_le_iff₀ hc).mp hlarge
    rw [show c/4*(1/(2*M)) = c/(4*(2*M)) by field_simp [hMp.ne'] <;> ring]
    apply (div_le_div_iff₀ (pow_pos hMp 2) (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_right h hMp.le
    nlinarith only [hh]
  have ht₀ : 0 < 1/(2*M) := by positivity
  have ht₁ : 1/(2*M) ≤ 1 := by
    rw [div_le_iff₀ hd]
    linarith
  have htp : (1/(2*M)) ≤ posPow (1/(2*M)) α := pow_self_le ht₀ ht₁ hα'
  have hStrict : posPow (1/(2*M)) α < posPow t α := by
    unfold posPow
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (Real.log_lt_log ht₀ ht) hα)
  have hL : 1 ≤ posPow l α := Real.one_le_exp (mul_nonneg hα.le (Real.log_nonneg hl))
  calc
    _ ≤ 2*Real.exp (-2*Real.log M) := mul_le_mul_of_nonneg_left hPower (by norm_num)
    _ ≤ (c/4)*(1/(2*M)) := hm
    _ < (c/4)*posPow t α := mul_lt_mul_of_pos_left (htp.trans_lt hStrict) (by positivity)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (show 0≤c/4 by positivity))
        (show 0 ≤ posPow t α by unfold posPow; positivity)
      simpa using hh

end CenterCount
#print axioms CenterCount.truncate_tail_absorb

-- Source: CenterGoalComparisons

namespace CenterCount

theorem balanced_goal_lower {α l l₁ l₂ a b : ℝ}
    (hα : 0 ≤ α) (hl : 0 < l) (ha : 0 < a) (hb : 0 < b)
    (h₁ : a*l ≤ l₁) (h₂ : b*l ≤ l₂)
    (hbase : 3/2 ≤ posPow a α + posPow b α) :
    (3/2)*posPow l α ≤ posPow l₁ α + posPow l₂ α := by
  have hk₁ := posPow_mono_base (mul_pos ha hl) h₁ hα
  have hk₂ := posPow_mono_base (mul_pos hb hl) h₂ hα
  rw [posPow_mul ha hl] at hk₁
  rw [posPow_mul hb hl] at hk₂
  have hh := mul_le_mul_of_nonneg_right hbase (show 0 ≤ posPow l α by unfold posPow; positivity)
  nlinarith only [hh,hk₁,hk₂]

theorem unbalanced_goal_lower {α l l₁ l₂ t a : ℝ}
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hl : 0 < l) (ht : 0 < t)
    (ha : 0 ≤ a) (ha' : a < 1)
    (h₁ : (3/4*t)*l ≤ l₁) (h₂ : (1-a)*l ≤ l₂)
    (hgain : a ≤ posPow t α/4) :
    posPow l α + (1/2)*posPow l α*posPow t α ≤ posPow l₁ α + posPow l₂ α := by
  have h := unbalanced_power_gain ha ha' ht hα' hgain
  have hp : 0 < (3/4)*t := by positivity
  have ha'' : 0 < 1-a := by linarith
  have hk₁ := posPow_mono_base (mul_pos hp hl) h₁ hα
  have hk₂ := posPow_mono_base (mul_pos ha'' hl) h₂ hα
  rw [posPow_mul hp hl] at hk₁
  rw [posPow_mul ha'' hl] at hk₂
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ posPow l α by unfold posPow; positivity)
  nlinarith only [hh,hk₁,hk₂]

theorem core_goal_dominates {α l l' ρ F F' : ℝ}
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hl : 0 < l) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1) (hl' : ρ*l ≤ l') (hF : F ≤ posPow l α)
    (hF' : posPow l' α ≤ F') :
    ρ * F ≤ F' := by
  calc
    _ ≤ ρ * posPow l α := mul_le_mul_of_nonneg_left hF hρ.le
    _ ≤ posPow ρ α * posPow l α :=
      mul_le_mul_of_nonneg_right (pow_self_le hρ hρ' hα') (by unfold posPow; positivity)
    _ = posPow (ρ*l) α := (posPow_mul hρ hl).symm
    _ ≤ posPow l' α := posPow_mono_base (mul_pos hρ hl) hl' hα
    _ ≤ _ := hF'

end CenterCount
#print axioms CenterCount.balanced_goal_lower
#print axioms CenterCount.unbalanced_goal_lower
#print axioms CenterCount.core_goal_dominates

-- Source: CenterActualCore

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

open scoped Classical in
/-- Construct the actual deterministic core in the parent index type from
its uniform active-index Fubini bound. -/
theorem actual_deterministic_core {I T : Type*} [Fintype T]
    (H : Finset I) (hH : H.Nonempty) (P : FiniteLaw H) (Q : FiniteLaw T)
    (hP : ∀ i, P.w i = (H.card : ℝ)⁻¹)
    (fail : I → T → ℝ) (hn : ∀ i t, 0 ≤ fail i t)
    (A t : ℝ) (ht : 0 < t)
    (hsmall : 2*A*posPow t (1/2) ≤ 1/2)
    (hFail : ∀ τ, P.E (fun i => fail i.val τ) ≤ 2*A*t) :
    ∃ G : Finset I, G ⊆ H ∧ G.Nonempty ∧
      (1 - 2*A*posPow t (1/2)) * (H.card : ℝ) ≤ (G.card : ℝ) ∧
      ∀ i ∈ G, Q.E (fail i) ≤ posPow t (1/2) := by
  classical
  let b := posPow t (1/2)
  have hb : 0 < b := by dsimp [b,posPow]; positivity
  let V : Finset H := Finset.univ.filter (fun i : H => Q.E (fail i.val) ≤ b)
  let G := V.map (Function.Embedding.subtype (fun i => i ∈ H))
  have hH' : 0 < Fintype.card H := by simpa only [Fintype.card_coe] using Finset.card_pos.mpr hH
  have hP' (i : H) : P.w i = (Fintype.card H : ℝ)⁻¹ := by simpa only [Fintype.card_coe] using hP i
  have h := core_card_of_uniform P Q (fun i : H => fail i.val) hH' hP'
    (2*A*t) b hb (fun i τ => hn i.val τ) hFail
  have hB : (2*A*t)/b = 2*A*b := by
    rw [mul_div_assoc]
    congr 1
    exact posPow_half_div ht
  rw [hB, Fintype.card_coe] at h
  have hsize : (1-2*A*b)*(H.card : ℝ) ≤ (G.card : ℝ) := by
    rw [Finset.card_map]
    exact h
  have hGt : 0 < (G.card : ℝ) := by
    have hpos : 0 < (1-2*A*b)*(H.card : ℝ) :=
      mul_pos (by dsimp [b]; linarith) (by exact_mod_cast Finset.card_pos.mpr hH)
    exact hpos.trans_le hsize
  refine ⟨G,?_,Finset.card_pos.mp (by exact_mod_cast hGt),hsize,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact j.property
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact (Finset.mem_filter.mp hj).2

end CenterCount
#print axioms CenterCount.actual_deterministic_core

-- Source: CenterAsymmetricEnd

namespace CenterCount

theorem bad_weight_over_bucket {W σ δ C c z bad : ℝ} (hW : 0 < W)
    (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hbucket : c*σ ≤ W*z) (hbad : bad ≤ C*δ*σ) :
    bad / W ≤ (C/c)*δ*z := by
  apply (div_le_iff₀ hW).mpr
  have h := mul_le_mul_of_nonneg_left hbucket (mul_nonneg (div_nonneg hC hc.le) hδ)
  have he : (C/c)*δ*(c*σ) = C*δ*σ := by field_simp <;> ring
  rw [he] at h
  exact hbad.trans (h.trans_eq (by ring))

/-- Final comparison in the asymmetric case, with the three error sources
each consuming at most one quarter of the same gain. -/
theorem asymmetric_split_contradiction
    {F lPower tPower g ε₁ ε₂ tail average : ℝ}
    (hF₀ : 0 ≤ F) (hF : F < lPower) (hlt : 0 < lPower)
    (ht : 0 < tPower) (hg : 0 < g)
    (he₁ : ε₁ ≤ g*tPower/4) (he₂ : ε₂ ≤ g*tPower/4)
    (hTail : tail ≤ g*lPower*tPower/4)
    (hLower : lPower * (1+g*tPower) ≤ average)
    (hUpper : average ≤ F*(1+ε₁+ε₂)+tail) : False := by
  have he := mul_le_mul_of_nonneg_left (show ε₁+ε₂ ≤ g*tPower/2 by linarith) hF₀
  have hf := mul_le_mul_of_nonneg_right hF.le (show 0 ≤ g*tPower/2 by positivity)
  have hpos : 0 < g*lPower*tPower := by positivity
  nlinarith only [he,hf,hpos,hF,hTail,hLower,hUpper]

end CenterCount
#print axioms CenterCount.bad_weight_over_bucket
#print axioms CenterCount.asymmetric_split_contradiction

-- Source: CenterBucketLaw

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

noncomputable def bucketLaw {J : Type*} (W : Finset J) (w : J → ℝ)
    (hw : ∀ j ∈ W, 0 ≤ w j) (hW : 0 < ∑ j ∈ W, w j) : FiniteLaw W := by
  classical
  refine ⟨fun t => w t.val / (∑ j ∈ W, w j), fun j => div_nonneg (hw j.val j.property) hW.le,?_⟩
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← Finset.sum_subtype W (fun _ => Iff.rfl) w]
  exact mul_inv_cancel₀ hW.ne'

open scoped Classical in
theorem bucket_failure_probability {J : Type*} (W : Finset J) (w : J → ℝ)
    (hw : ∀ j ∈ W, 0 ≤ w j) (hW : 0 < ∑ j ∈ W, w j)
    (bad : J → Prop) :
    eventProb (bucketLaw W w hw hW) (fun j => bad j.val) =
      (∑ j ∈ W.filter bad, w j)/(∑ j ∈ W, w j) := by
  classical
  unfold eventProb FiniteLaw.E
  change (∑ j : W, (w j.val / ∑ t ∈ W, w t) * (if bad j.val then 1 else 0)) = _
  rw [Finset.sum_filter]
  rw [Finset.sum_subtype W (fun _ => Iff.rfl) (fun j => if bad j then w j else 0)]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp_all

open scoped Classical in
theorem bucket_failure_given_weighted_loss {J : Type*} (W : Finset J) (w : J → ℝ)
    (hw : ∀ j ∈ W, 0 ≤ w j) (hW : 0 < ∑ j ∈ W, w j)
    (bad : J → Prop) (C c δ σ z : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hbucket : c*σ ≤ (∑ j ∈ W, w j)*z)
    (hbad : (∑ j ∈ W.filter bad, w j) ≤ C*δ*σ) :
    eventProb (bucketLaw W w hw hW) (fun j => bad j.val) ≤ (C/c)*δ*z := by
  rw [bucket_failure_probability]
  exact bad_weight_over_bucket hW hc hC hδ hbucket hbad

end CenterCount
#print axioms CenterCount.bucket_failure_probability
#print axioms CenterCount.bucket_failure_given_weighted_loss

-- Source: CenterWitnessChoice

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

open scoped Classical in
structure WitnessChoice
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    {x : Row → Fin m → ℕ} {P : I → FiniteLaw Row} {M : ℕ} {Ch : ℝ}
    (c : I → Fin m → Fin B) (s : InductionState (B := B) x P M Ch)
    (δ σ : ℝ) (k : ℕ) (S : Finset (Test m B)) (b : Test m B → Bool)
    (Hcore : Finset I) where
  h : I
  hActive : h ∈ s.H
  hMass : ((8 : ℝ)^(k+S.card))⁻¹ ≤
    weightMass (P h) (historyEvent x (s.history h) ∩ patternEvent x S b)
  hPrefer : b ∈ witnessSet x P Hcore (fun j => historyEvent x (s.history j))
    (varyingTests c Hcore) S k → h ∈ Hcore
  profile : Fin m → ℝ
  hProfile : IsErrorProfile x (c h) (P h)
    (historyEvent x (s.history h) ∩ patternEvent x S b) δ σ profile

/-- Select all parent witnesses and their witness-event profiles before
sampling a splitting triple. The profile belongs to E_h intersect the
entire S-pattern, not to E_h alone. -/
theorem choose_witness_profiles_before_split
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    {x : Row → Fin m → ℕ} {P : I → FiniteLaw Row} {M : ℕ} {Ch : ℝ}
    (c : I → Fin m → Fin B) (s : InductionState (B := B) x P M Ch)
    (hM : 0 < M) (hCh : 0 ≤ Ch) {k : ℕ} (hk : Ch * Real.log M ≤ (k : ℝ))
    (δ σ : ℝ) (hTable : ∀ (h : I) (A : Finset (Test m B × Bool)), A.card ≤ 2*k →
      let E := signedEvent x A
      ((8 : ℝ)^(2*k))⁻¹ ≤ weightMass (P h) E → ∃ e, IsErrorProfile x (c h) (P h) E δ σ e)
    (Hcore : Finset I) (hc : Hcore ⊆ s.H) :
    Nonempty (∀ (S : Finset (Test m B)), S.card < k →
        ∀ (b : Test m B → Bool), b ∈ witnessSet x P s.H
          (fun j => historyEvent x (s.history j)) (varyingTests c s.H) S k →
            WitnessChoice c s δ σ k S b Hcore) := by
  classical
  have hExists (S : Finset (Test m B)) (hS : S.card < k) (b : Test m B → Bool)
      (hb : b ∈ witnessSet x P s.H (fun j => historyEvent x (s.history j)) (varyingTests c s.H) S k) :
      Nonempty (WitnessChoice c s δ σ k S b Hcore) := by
    obtain ⟨pick,hpick,hprefer⟩ := preselected_witnesses x P (U' := varyingTests c Hcore)
      (E := fun j => historyEvent x (s.history j)) (S := S) k hc
    let br : {b // b ∈ witnessSet x P s.H (fun j => historyEvent x (s.history j))
      (varyingTests c s.H) S k} := ⟨b,hb⟩
    have h := hpick br
    obtain ⟨e,he⟩ := state_preselected_witness_profile c s hM hCh hk δ σ hTable h.1 S b hS h.2
    exact ⟨⟨pick br,h.1,h.2,hprefer br,e,he⟩⟩
  exact ⟨fun S hS b hb => Classical.choice (hExists S hS b hb)⟩

end CenterCount
#print axioms CenterCount.choose_witness_profiles_before_split

-- Source: CenterWitnessRadiusFailure

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

/-- A single witness profile may be any vector satisfying the table
energy bound. Its failure probability is controlled after restricting to
the heavy bucket. -/
theorem witness_profile_bucket_failure {m n : ℕ}
    (W : Finset (Triple m)) (hWsub : W ⊆ tripleSet m n)
    (hw : ∀ j ∈ W, 0 ≤ tripleWeight j) (hW : 0 < ∑ j ∈ W, tripleWeight j)
    (e : Fin m → ℝ) (he : ∀ i, 0 ≤ e i)
    (δ σ c tPower : ℝ) (hδ : 0 ≤ δ) (hc : 0 < c)
    (havg : (∑ i, e i^2)/(m : ℝ) ≤ δ*σ)
    (hbucket : c*σ ≤ (∑ j ∈ W, tripleWeight j)*tPower) :
    eventProb (bucketLaw W tripleWeight hw hW) (fun j => (2:ℝ)^j.val.2.2/16 < e j.val.1) ≤
      ((2048/3)/c)*δ*tPower := by
  classical
  let bad := fun j : Triple m => (2:ℝ)^j.2.2/16 < e j.1
  apply bucket_failure_given_weighted_loss W tripleWeight hw hW bad (2048/3) c δ σ tPower
    hc (by norm_num) hδ hbucket
  have hsub : W.filter bad ⊆ (tripleSet m n).filter bad := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨hWsub (Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2⟩
  have hb : (∑ j ∈ W.filter bad, tripleWeight j) ≤
      ∑ j ∈ (tripleSet m n).filter bad, tripleWeight j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by unfold tripleWeight; positivity)
  change (∑ j ∈ W.filter bad, tripleWeight j) ≤ _
  refine hb.trans ?_
  rw [Finset.sum_filter]
  have hEq : (∑ j ∈ tripleSet m n, if bad j then tripleWeight j else 0) =
      ∑ j ∈ tripleSet m n, tripleWeight j*(if bad j then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all
  rw [hEq,sum_triple_weight]
  have hLocal (i : Fin m) :
      (∑ r ∈ Finset.range n, ((2:ℝ)^r)^2 *
        ((if bad (i,true,r) then 1 else 0)+(if bad (i,false,r) then 1 else 0))) ≤
        (2048/3)*e i^2 := by
    have h := error_profile_dyadic_sum n (e i) (he i)
    rw [Finset.sum_filter,Finset.mul_sum] at h
    refine le_trans ?_ h
    apply Finset.sum_le_sum
    intro r _
    have heq : ((2 : ℝ)^r/16 < e i) ↔ ((2 : ℝ)^r < 16*e i) := by
      rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 16), mul_comm]
    simp only [bad,heq]
    split <;> simp_all <;> nlinarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hLocal i)
  rw [← Finset.mul_sum] at hsum
  have h' := div_le_div_of_nonneg_right hsum (show 0 ≤ (m : ℝ) by positivity)
  refine h'.trans ?_
  rw [mul_div_assoc]
  nlinarith [mul_le_mul_of_nonneg_left havg (by norm_num : (0:ℝ) ≤ 2048/3)]

end CenterCount
#print axioms CenterCount.witness_profile_bucket_failure

-- Source: CenterLargeWitnessBridge

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

open scoped Classical in
theorem extend_good_large_witness
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) (c : I → Fin m → Fin B)
    (H : Finset I) (history : I → List (Test m B × Bool))
    (U S : Finset (Test m B)) (k : ℕ) {h : I} (hH : h ∈ H)
    (hS : S ⊆ U) (b : Test m B → Bool) (hb : CanonicalPattern S b)
    {j : Test m B} (hj : j ∈ U) (hjS : j ∉ S)
    (s : Bool) (r δ σ : ℝ) (hr : 0 < r)
    (hmarg : r/8 ≤ if s then centerVal (c h) j.1 - (j.2.val.val : ℝ)
                          else (j.2.val.val : ℝ) - centerVal (c h) j.1)
    {e : Fin m → ℝ} (he : e j.1 ≤ r/16)
    (hprofile : IsErrorProfile x (c h) (P h)
      (historyEvent x (history h) ∩ patternEvent x S b) δ σ e)
    (hmass : ((8 : ℝ)^(k+S.card))⁻¹ ≤ weightMass (P h)
      (historyEvent x (history h) ∩ patternEvent x S b)) :
    setSign j s b ∈ witnessSet x P H (fun i => historyEvent x (history i)) U (insert j S) k := by
  classical
  let A := (history h).toFinset
  let B₀ := A ∪ S.image (fun t => (t,b t))
  have hE : signedEvent x B₀ = historyEvent x (history h) ∩ patternEvent x S b := by
    exact signedEvent_union x _ _
  have him : weightMass (P h) (signedEvent x B₀)/8 ≤
      weightMass (P h) (signedEvent x (insert (j,s) B₀)) := by
    have hsgn : weightMass (P h) (signedEvent x B₀ ∩ signedEvent x {(j,s)}) ≥
        weightMass (P h) (signedEvent x B₀)/8 := by
      rw [hE]
      cases s
      · exact profile_margin_negative x (c h) (P h)
          (historyEvent x (history h) ∩ patternEvent x S b) δ σ hprofile j hr (by simpa using hmarg) he
      · exact profile_margin_positive x (c h) (P h)
          (historyEvent x (history h) ∩ patternEvent x S b) δ σ hprofile j hr (by simpa using hmarg) he
    rw [← signedEvent_union] at hsgn
    have heq : B₀ ∪ {(j,s)} = insert (j,s) B₀ := by
      ext a
      simp [or_comm]
    rwa [heq] at hsgn
  exact witness_extend_large x P k hj hjS hH hS hb A rfl (by rwa [hE]) him

end CenterCount
#print axioms CenterCount.extend_good_large_witness

-- Source: CenterWitnessFailure

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

open scoped Classical in
theorem preselected_expected_loss
    {Triple Pattern : Type*} [Fintype Triple] [DecidableEq Pattern]
    (Q : FiniteLaw Triple) (all core : Finset Pattern) (hsub : core ⊆ all)
    (failedLarge failedError : Triple → Pattern → Prop) (u v : ℝ)
    (huv : 0 ≤ u+v)
    (hLarge : ∀ b ∈ core,
      Q.E (fun t => if failedLarge t b then (1:ℝ) else 0) ≤ u)
    (hError : ∀ b ∈ core,
      Q.E (fun t => if failedError t b then (1:ℝ) else 0) ≤ v) :
    Q.E (fun t => ∑ b ∈ all,
      if b ∉ core ∨ failedLarge t b ∨ failedError t b then (1:ℝ) else 0) ≤
      ((all.card : ℝ)-core.card) + all.card*(u+v) := by
  classical
  apply expected_lost_patterns Q all core hsub _ (u+v) huv
  · intro t b hb
    split <;> norm_num
  · intro b hb
    have hpt (t : Triple) :
        (if b ∉ core ∨ failedLarge t b ∨ failedError t b then (1:ℝ) else 0) ≤
        (if failedLarge t b then (1:ℝ) else 0) + (if failedError t b then 1 else 0) := by
      by_cases h : failedLarge t b <;> by_cases h' : failedError t b <;> simp [hb,h,h']
    refine (Q.E_mono hpt).trans ?_
    rw [Q.E_add]
    exact add_le_add (hLarge b hb) (hError b hb)

end CenterCount
#print axioms CenterCount.preselected_expected_loss

namespace CenterCount
open CriticalEntropy

open scoped Classical in
theorem good_pattern_complement_count
    {Triple Pattern : Type*} [DecidableEq Pattern]
    (all core : Finset Pattern)
    (failedLarge failedError : Triple → Pattern → Prop) (t : Triple) :
    let G := all.filter (fun b => b ∈ core ∧ ¬failedLarge t b ∧ ¬failedError t b)
    (all.card : ℝ)-(G.card : ℝ) =
      ∑ b ∈ all, if b ∉ core ∨ failedLarge t b ∨ failedError t b then (1:ℝ) else 0 := by
  classical
  let good := fun b => b ∈ core ∧ ¬failedLarge t b ∧ ¬failedError t b
  let G := all.filter good
  have hpart : (G.card : ℝ) + ((all.filter (fun b => ¬ good b)).card : ℝ) = all.card := by
    have hh := Finset.sum_filter_add_sum_filter_not all good (fun _ => (1:ℝ))
    simpa [G] using hh
  have heq : (∑ b ∈ all, if b ∉ core ∨ failedLarge t b ∨ failedError t b then (1:ℝ) else 0)
      = ((all.filter (fun b => ¬ good b)).card : ℝ) := by
    have hh : ∀ b, (b ∉ core ∨ failedLarge t b ∨ failedError t b) ↔ ¬good b := by
      intro b
      simp only [good, not_and_or, not_not]
    simp_rw [hh]
    rw [← Finset.sum_filter]
    simp
  change (all.card : ℝ)-(G.card : ℝ) = _
  linarith

open scoped Classical in
theorem expected_filtered_loss {Triple Pattern : Type*} [Fintype Triple] [DecidableEq Pattern]
    (Q : FiniteLaw Triple) (all core : Finset Pattern) (hsub : core ⊆ all)
    (failedLarge failedError : Triple → Pattern → Prop) (u v : ℝ)
    (huv : 0 ≤ u+v)
    (hLarge : ∀ b ∈ core, Q.E (fun t => if failedLarge t b then (1:ℝ) else 0) ≤ u)
    (hError : ∀ b ∈ core, Q.E (fun t => if failedError t b then (1:ℝ) else 0) ≤ v) :
    let G := fun t => all.filter (fun b => b ∈ core ∧ ¬failedLarge t b ∧ ¬failedError t b)
    Q.E (fun t => (all.card : ℝ)-((G t).card : ℝ)) ≤
      ((all.card : ℝ)-core.card)+all.card*(u+v) := by
  dsimp only
  simp_rw [good_pattern_complement_count all core failedLarge failedError]
  exact preselected_expected_loss Q all core hsub failedLarge failedError u v huv hLarge hError

end CenterCount
#print axioms CenterCount.good_pattern_complement_count
#print axioms CenterCount.expected_filtered_loss

-- Source: CenterActualSplitSum

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

/-- Summation for actual center potentials: omit the separating test from
both children, pair short levels, and pay twice the parent's top level. -/
theorem actual_split_sum {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row)
    {H H₀ H₁ : Finset I} {E E₀ E₁ : I → Finset Row}
    {U U₀ U₁ : Finset (Test m B)} (k q : ℕ) (hq : q ≠ 0)
    (hH₀ : H₀ ⊆ H) (hH₁ : H₁ ⊆ H)
    (he₀ : ∀ h ∈ H₀, E₀ h ⊆ E h) (he₁ : ∀ h ∈ H₁, E₁ h ⊆ E h)
    {j : Test m B} (hj : j ∈ U) (hU₀ : U₀ ⊆ U.erase j) (hU₁ : U₁ ⊆ U.erase j)
    (loss : Finset (Test m B) → ℝ)
    (hlow : ∀ S ∈ (U.erase j).powerset.filter (fun S => S.card < k),
      potentialTerm x P H₀ E₀ U₀ S k q + potentialTerm x P H₁ E₁ U₁ S k q ≤
      potentialTerm x P H E U S k q + potentialTerm x P H E U (insert j S) k q + loss S) :
    potential x P H₀ E₀ U₀ k q + potential x P H₁ E₁ U₁ k q ≤
      potential x P H E U k q +
        (∑ S ∈ (U.erase j).powerset.filter (fun S => S.card < k), loss S) +
        2 * ∑ S ∈ U.powersetCard k, potentialTerm x P H E U S k q := by
  classical
  let V := U.erase j
  let A := U.powerset.filter (fun S => S.card ≤ k)
  let L := V.powerset.filter (fun S => S.card < k)
  let T := V.powersetCard k
  let f (S : Finset (Test m B)) := potentialTerm x P H E U S k q
  let y (S : Finset (Test m B)) := potentialTerm x P H₀ E₀ U₀ S k q
  let z (S : Finset (Test m B)) := potentialTerm x P H₁ E₁ U₁ S k q
  have hd : Disjoint L T := by
    rw [Finset.disjoint_left]
    intro S hs ht
    have ha := (Finset.mem_filter.mp hs).2
    have hb := (Finset.mem_powersetCard.mp ht).2
    omega
  have hE : V.powerset.filter (fun S => S.card ≤ k) = L ∪ T := by
    ext S
    simp only [L,T,Finset.mem_filter,Finset.mem_powerset,Finset.mem_powersetCard,Finset.mem_union]
    constructor
    · rintro ⟨hs,hk'⟩
      by_cases hlt : S.card < k
      · exact Or.inl ⟨hs,hlt⟩
      · exact Or.inr ⟨hs, by omega⟩
    · rintro (⟨hs,hlt⟩ | ⟨hs,he⟩)
      · exact ⟨hs,hlt.le⟩
      · exact ⟨hs,he.le⟩
  have hno : ∀ S ∈ L, j ∉ S := by
    intro S hs hjs
    have hsub : S ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    exact (Finset.not_mem_erase j U) (hsub hjs)
  have hvU : V ⊆ U := Finset.erase_subset _ _
  have hL : L ⊆ A := by
    intro S hs
    have hh := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hh.1).trans hvU), hh.2.le⟩
  have hJ : ∀ S ∈ L, insert j S ∈ A := by
    intro S hs
    have hh := Finset.mem_filter.mp (hL hs)
    have hlt := (Finset.mem_filter.mp hs).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hj (Finset.mem_powerset.mp hh.1)),?_⟩
    rw [Finset.card_insert_of_not_mem (hno S hs)]
    omega
  have hfn (S) : 0 ≤ f S := by unfold f potentialTerm; positivity
  have ht : ∀ S ∈ T, y S + z S ≤ 2*f S := by
    intro S hs
    have ha : ((witnessSet x P H₀ E₀ U₀ S k).card : ℝ) ≤ (witnessSet x P H E U S k).card := by
      exact_mod_cast witness_subfamily_count x P k hH₀ (hU₀.trans hvU) he₀
    have hb : ((witnessSet x P H₁ E₁ U₁ S k).card : ℝ) ≤ (witnessSet x P H E U S k).card := by
      exact_mod_cast witness_subfamily_count x P k hH₁ (hU₁.trans hvU) he₁
    have ha' : y S ≤ f S := by
      unfold y f potentialTerm
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ha (by positivity)) q
    have hb' : z S ≤ f S := by
      unfold z f potentialTerm
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hb (by positivity)) q
    linarith
  have htail : (∑ S ∈ T, f S) ≤ ∑ S ∈ U.powersetCard k, f S := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro S hs
      have hh := Finset.mem_powersetCard.mp hs
      exact Finset.mem_powersetCard.mpr ⟨hh.1.trans hvU,hh.2⟩
    · intro S _ _
      exact hfn S
  have hh := split_total_bound j L T A f y z loss hd hfn hno hL hJ hlow ht
  rw [potential_extend_tests x P H₀ E₀ k q hq hU₀,
      potential_extend_tests x P H₁ E₁ k q hq hU₁, hE]
  change (∑ S ∈ L ∪ T, y S) + (∑ S ∈ L ∪ T, z S) ≤
    (∑ S ∈ A, f S) + (∑ S ∈ L, loss S) + 2 * ∑ S ∈ U.powersetCard k, f S
  linarith

end CenterCount
#print axioms CenterCount.actual_split_sum

namespace CenterCount
open CriticalEntropy

theorem balanced_actual_upper
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row)
    {H H₀ H₁ : Finset I} {E E₀ E₁ : I → Finset Row}
    {U U₀ U₁ : Finset (Test m B)} (k q : ℕ) (hq : q ≠ 0)
    (hH₀ : H₀ ⊆ H) (hH₁ : H₁ ⊆ H)
    (he₀ : ∀ h ∈ H₀, E₀ h ⊆ E h) (he₁ : ∀ h ∈ H₁, E₁ h ⊆ E h)
    {j : Test m B} (hj : j ∈ U) (hU₀ : U₀ ⊆ U.erase j) (hU₁ : U₁ ⊆ U.erase j)
    (hsgn₀ : ∀ h ∈ H₀, ∀ r ∈ E₀ h, strictTest x j false r)
    (hsgn₁ : ∀ h ∈ H₁, ∀ r ∈ E₁ h, strictTest x j true r)
    (hk : 3 ≤ k) (hf : 1 ≤ potential x P H E U k q)
    (hTail : (∑ S ∈ U.powersetCard k, potentialTerm x P H E U S k q) ≤ (1/2)^k) :
    potential x P H₀ E₀ U₀ k q + potential x P H₁ E₁ U₁ k q ≤
      (5/4) * potential x P H E U k q := by
  classical
  have h := actual_split_sum x P k q hq hH₀ hH₁ he₀ he₁ hj hU₀ hU₁ (fun _ => 0)
    (fun S hS => by
      have hno : j ∉ S := fun hjS => Finset.not_mem_erase j U
        ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hjS)
      simpa using balanced_actual_pointwise x P k q hH₀ hH₁
        (hU₀.trans (Finset.erase_subset _ _)) (hU₁.trans (Finset.erase_subset _ _))
        he₀ he₁ hj hno hsgn₀ hsgn₁)
  simp only [Finset.sum_const_zero, add_zero] at h
  have hkpow := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hk
  norm_num at hkpow
  linarith

end CenterCount
#print axioms CenterCount.balanced_actual_upper

-- Source: CenterDeficits

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

theorem potentialTerm_mono
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row)
    {H H' : Finset I} {E E' : I → Finset Row}
    {U U' S : Finset (Test m B)} (k q : ℕ) (hH : H' ⊆ H) (hU : U' ⊆ U)
    (he : ∀ h ∈ H', E' h ⊆ E h) :
    potentialTerm x P H' E' U' S k q ≤ potentialTerm x P H E U S k q := by
  unfold potentialTerm
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast witness_subfamily_count x P k hH hU he

/-- Restricting to the short levels of a potential deficit only decreases
it, because every witnessed-set term is monotone under narrowing. -/
theorem potential_short_deficit
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row)
    {H H' : Finset I} {E E' : I → Finset Row}
    {U U' : Finset (Test m B)} (k q : ℕ) (hq : q ≠ 0)
    (hH : H' ⊆ H) (hU : U' ⊆ U) (he : ∀ h ∈ H', E' h ⊆ E h) :
    (∑ S ∈ U.powerset.filter (fun S => S.card < k),
      (potentialTerm x P H E U S k q - potentialTerm x P H' E' U' S k q)) ≤
    potential x P H E U k q - potential x P H' E' U' k q := by
  classical
  rw [potential_extend_tests x P H' E' k q hq hU]
  change _ ≤ (∑ S ∈ U.powerset.filter (fun S => S.card ≤ k), potentialTerm x P H E U S k q) -
    ∑ S ∈ U.powerset.filter (fun S => S.card ≤ k), potentialTerm x P H' E' U' S k q
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S hS
    obtain ⟨hU, hS⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr ⟨hU,hS.le⟩
  · intro S _ _
    exact sub_nonneg.mpr (potentialTerm_mono x P k q hH hU he)

theorem potential_short_value
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row)
    (H : Finset I) (E : I → Finset Row) (U : Finset (Test m B)) (k q : ℕ) :
    (∑ S ∈ U.powerset.filter (fun S => S.card < k), potentialTerm x P H E U S k q) ≤
      potential x P H E U k q := by
  classical
  unfold potential potentialTerm
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S hS
    obtain ⟨hU,hS⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr ⟨hU,hS.le⟩
  · intro S _ _
    positivity

end CenterCount
#print axioms CenterCount.potentialTerm_mono
#print axioms CenterCount.potential_short_deficit
#print axioms CenterCount.potential_short_value

-- Source: CenterExpectedSplit

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

/-- Sum the expected witness loss over a fixed parent short-level support.
The core deficit enters additively and has no q multiplier. -/
theorem expected_asymmetric_split_bound
    {Triple Key : Type*} [Fintype Triple]
    (Q : FiniteLaw Triple) (A : Finset Key)
    (F Fcore tail η : ℝ) (hη : 0 ≤ η)
    (f core : Key → ℝ) (child : Triple → ℝ) (loss : Triple → Key → ℝ)
    (hpt : ∀ t, child t ≤ F + (∑ S ∈ A, loss t S) + 2*tail)
    (hmean : ∀ S ∈ A, Q.E (fun t => loss t S) ≤ 2*(f S - core S) + 2*η*f S)
    (hcore : (∑ S ∈ A, (f S - core S)) ≤ F - Fcore)
    (hshort : (∑ S ∈ A, f S) ≤ F) :
    Q.E child ≤ F + 2*(F-Fcore) + 2*η*F + 2*tail := by
  have hsum : (∑ S ∈ A, Q.E (fun t => loss t S)) ≤
      2*(∑ S ∈ A, (f S-core S))+(2*η)*∑ S ∈ A, f S := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hmean
  have hsum₂ := mul_le_mul_of_nonneg_left hcore (by norm_num : (0:ℝ) ≤ 2)
  have hsum₃ := mul_le_mul_of_nonneg_left hshort (by positivity : 0 ≤ 2*η)
  calc
    Q.E child ≤ Q.E (fun t => F + (∑ S ∈ A, loss t S) + 2*tail) := Q.E_mono hpt
    _ = F + (∑ S ∈ A, Q.E (fun t => loss t S)) + 2*tail := by
      rw [Q.E_add, Q.E_add, Q.E_const, Q.E_const, expectation_sum]
    _ ≤ _ := by nlinarith only [hsum,hsum₂,hsum₃]

/-- The loss estimate from a deterministic core of relative size at least
1 - 2A√t. The preselected witness failure estimate is √t+Cδt^α. -/
theorem asymmetric_upper_with_core
    {Triple : Type*} [Fintype Triple] (Q : FiniteLaw Triple)
    (child : Triple → ℝ) {F Fcore tail a b δ C : ℝ}
    (hcore : (1-2*a*b)*F ≤ Fcore)
    (h : Q.E child ≤ F + 2*(F-Fcore) + 2*(b+C*δ)*F + 2*tail) :
    Q.E child ≤ F*(1+(4*a+2)*b+2*C*δ) + 2*tail := by nlinarith

end CenterCount
#print axioms CenterCount.expected_asymmetric_split_bound
#print axioms CenterCount.asymmetric_upper_with_core

-- Source: CenterActualExpected

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

/-- Actual center-potential expectation, allowing every split to use a
different separating test and leaving the large child's event unchanged. -/
theorem actual_expected_asymmetric_upper
    {Row I T : Type*} [Fintype Row] [Fintype T] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) (Q : FiniteLaw T)
    {H Hcore : Finset I} {E : I → Finset Row} {U Ucore : Finset (Test m B)}
    (hcore : Hcore ⊆ H) (hUcore : Ucore ⊆ U)
    (small large : T → Finset I) (Esm : T → I → Finset Row)
    (Usm Ulg : T → Finset (Test m B)) (chosen : T → Test m B)
    (k q : ℕ) (hq : q ≠ 0) (η : ℝ) (hη : 0 ≤ η)
    (loss : T → Finset (Test m B) → ℝ)
    (hn : ∀ t S, 0 ≤ loss t S)
    (hsm : ∀ t, small t ⊆ H) (hlg : ∀ t, large t ⊆ H)
    (he : ∀ t h, h ∈ small t → Esm t h ⊆ E h)
    (hj : ∀ t, chosen t ∈ U)
    (hu₀ : ∀ t, Usm t ⊆ U.erase (chosen t)) (hu₁ : ∀ t, Ulg t ⊆ U.erase (chosen t))
    (hshort : ∀ t S, S ∈ (U.erase (chosen t)).powerset.filter (fun S => S.card < k) →
      potentialTerm x P (small t) (Esm t) (Usm t) S k q +
        potentialTerm x P (large t) E (Ulg t) S k q ≤
      potentialTerm x P H E U S k q + potentialTerm x P H E U (insert (chosen t) S) k q + loss t S)
    (hmean : ∀ S ∈ U.powerset.filter (fun S => S.card < k),
      Q.E (fun t => loss t S) ≤
        2 * (potentialTerm x P H E U S k q - potentialTerm x P Hcore E Ucore S k q) +
          2*η*potentialTerm x P H E U S k q) :
    Q.E (fun t => potential x P (small t) (Esm t) (Usm t) k q +
      potential x P (large t) E (Ulg t) k q) ≤
    potential x P H E U k q +
      2*(potential x P H E U k q - potential x P Hcore E Ucore k q) +
        2*η*potential x P H E U k q +
          2*∑ S ∈ U.powersetCard k, potentialTerm x P H E U S k q := by
  classical
  apply expected_asymmetric_split_bound Q (U.powerset.filter (fun S => S.card < k))
    (potential x P H E U k q) (potential x P Hcore E Ucore k q)
    (∑ S ∈ U.powersetCard k, potentialTerm x P H E U S k q) η hη
    (fun S => potentialTerm x P H E U S k q) (fun S => potentialTerm x P Hcore E Ucore S k q)
    _ loss
  · intro t
    have h := actual_split_sum x P k q hq (hsm t) (hlg t) (he t) (fun _ _ => Finset.Subset.rfl)
      (hj t) (hu₀ t) (hu₁ t) (loss t) (hshort t)
    refine h.trans ?_
    have hx : (∑ S ∈ (U.erase (chosen t)).powerset.filter (fun S => S.card < k), loss t S) ≤
        ∑ S ∈ U.powerset.filter (fun S => S.card < k), loss t S := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro S hS
        obtain ⟨hL,hk⟩ := Finset.mem_filter.mp hS
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          ((Finset.mem_powerset.mp hL).trans (Finset.erase_subset _ _)),hk⟩
      · intro S _ _
        exact hn t S
    linarith
  · exact hmean
  · exact potential_short_deficit x P k q hq hcore hUcore (fun _ _ => Finset.Subset.rfl)
  · exact potential_short_value x P H E U k q

end CenterCount
#print axioms CenterCount.actual_expected_asymmetric_upper

-- Source: CenterActualAsymmetricProof

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

open scoped Classical in
/-- The full asymmetric potential inequality, from the two preselected
witness failure events. No assumption of symmetric narrowing, and no
q factor in either failure budget. -/
theorem asymmetric_proof_from_witness_failures
    {Row I T : Type*} [Fintype Row] [Fintype T] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) (Q : FiniteLaw T)
    {H Hcore : Finset I} {E : I → Finset Row} {U Ucore : Finset (Test m B)}
    (hcore : Hcore ⊆ H) (hUcore : Ucore ⊆ U)
    (small large : T → Finset I) (Esm : T → I → Finset Row)
    (Usm Ulg : T → Finset (Test m B)) (chosen : T → Test m B) (sign : T → Bool)
    (k q : ℕ) (η₁ η₂ : ℝ) (hη : 0 ≤ η₁+η₂)
    (badSide badError : T → Finset (Test m B) → (Test m B → Bool) → Prop)
    (hsm : ∀ t, small t ⊆ H) (hlg : ∀ t, large t ⊆ H)
    (he : ∀ t h, h ∈ small t → Esm t h ⊆ E h)
    (hj : ∀ t, chosen t ∈ U)
    (hu₀ : ∀ t, Usm t ⊆ U.erase (chosen t)) (hu₁ : ∀ t, Ulg t ⊆ U.erase (chosen t))
    (hsgn : ∀ t h, h ∈ small t → ∀ r ∈ Esm t h, strictTest x (chosen t) (sign t) r)
    (hgood : ∀ t S b, chosen t ∉ S → S.card < k →
      b ∈ witnessSet x P Hcore E Ucore S k → ¬badSide t S b → ¬badError t S b →
      setSign (chosen t) (!(sign t)) b ∈ witnessSet x P H E U (insert (chosen t) S) k)
    (hfail₁ : ∀ S, S.card < k → ∀ b ∈ witnessSet x P Hcore E Ucore S k,
      Q.E (fun t => if badSide t S b then (1:ℝ) else 0) ≤ η₁)
    (hfail₂ : ∀ S, S.card < k → ∀ b ∈ witnessSet x P Hcore E Ucore S k,
      Q.E (fun t => if badError t S b then (1:ℝ) else 0) ≤ η₂) :
    Q.E (fun t => potential x P (small t) (Esm t) (Usm t) k (q+1) +
      potential x P (large t) E (Ulg t) k (q+1)) ≤
    potential x P H E U k (q+1) +
      2*(potential x P H E U k (q+1) - potential x P Hcore E Ucore k (q+1)) +
        2*(η₁+η₂)*potential x P H E U k (q+1) +
          2*∑ S ∈ U.powersetCard k, potentialTerm x P H E U S k (q+1) := by
  classical
  let parent S := witnessSet x P H E U S k
  let core S := witnessSet x P Hcore E Ucore S k
  let good (t : T) (S : Finset (Test m B)) :=
    (parent S).filter (fun b => b ∈ core S ∧ ¬badSide t S b ∧ ¬badError t S b)
  let loss (t : T) (S : Finset (Test m B)) :=
    (2*((parent S).card : ℝ)^q*(((parent S).card : ℝ)-((good t S).card : ℝ))) / ((3/2)^S.card)^(q+1)
  have hcoreSub (S) : core S ⊆ parent S :=
    witnessSet_mono x P k hcore hUcore (fun _ _ => Finset.Subset.rfl)
  have hloss (t : T) (S : Finset (Test m B)) : 0 ≤ loss t S := by
    have hC : ((good t S).card : ℝ) ≤ (parent S).card := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    dsimp [loss]
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hC)) (by positivity)
  refine actual_expected_asymmetric_upper x P Q hcore hUcore small large Esm Usm Ulg chosen
    k (q+1) (by omega) (η₁+η₂) hη loss hloss hsm hlg he hj hu₀ hu₁ ?_ ?_
  · intro t S hS
    have hS' := Finset.mem_filter.mp hS
    have hjS : chosen t ∉ S := fun hh => Finset.not_mem_erase _ _
      (Finset.mem_powerset.mp hS'.1 hh)
    have ht := asymmetric_actual_pointwise x P k q (hsm t) (hlg t)
      ((hu₀ t).trans (Finset.erase_subset _ _)) ((hu₁ t).trans (Finset.erase_subset _ _))
      (he t) (hj t) hjS (hsgn t) (good t S) (Finset.filter_subset _ _)
      (fun b hb => by
        have hh := (Finset.mem_filter.mp hb).2
        exact hgood t S b hjS hS'.2 hh.1 hh.2.1 hh.2.2)
    dsimp only at ht
    simpa [loss,parent,add_comm] using ht
  · intro S hS
    let u : ℝ := (parent S).card
    let u' : ℝ := (core S).card
    let D := (3/2 : ℝ)^S.card
    have hu' : 0 ≤ u' := by dsimp [u']; positivity
    have hle : u' ≤ u := by
      dsimp [u,u']
      exact_mod_cast Finset.card_le_card (hcoreSub S)
    have hD : 0 < D := by dsimp [D]; positivity
    have hS' := (Finset.mem_filter.mp hS).2
    have hm := expected_filtered_loss Q (parent S) (core S) (hcoreSub S)
      (fun t b => badSide t S b) (fun t b => badError t S b) η₁ η₂
      hη (hfail₁ S hS') (hfail₂ S hS')
    have hh := normalized_expected_loss q hu' hle hD hm
    change (2*u^q*Q.E (fun t => u-(good t S).card))/D^(q+1) ≤ _ at hh
    have hEq : Q.E (fun t => loss t S) = (2*u^q*Q.E (fun t => u-(good t S).card))/D^(q+1) := by
      have heq : (fun t => loss t S) =
          (fun t => (2*u^q/D^(q+1))*(u-(good t S).card)) := by
        funext t
        unfold loss u D
        ring
      rw [heq, Q.E_smul]
      ring
    rw [hEq]
    exact hh

end CenterCount
#print axioms CenterCount.asymmetric_proof_from_witness_failures

-- Source: CenterUnbalancedChildren

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

open scoped Classical in
theorem actual_unbalanced_children
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    {x : Row → Fin m → ℕ} {P : I → FiniteLaw Row} {M : ℕ} {Ch : ℝ}
    (st : InductionState (B := B) x P M Ch) (c : I → Fin m → Fin B)
    (hM : 0 < M) (hCh : 0 ≤ Ch) (hCh₂ : 1 ≤ Ch*Real.log 2)
    (UQ : FiniteLaw st.H) (hUQ : ∀ h, UQ.w h = (Fintype.card st.H : ℝ)⁻¹)
    (z : Fin m → Fin B) (e : st.H → Fin m → ℝ) (δ σ : ℝ)
    (hE : ∀ h : st.H, IsErrorProfile x (c h.val) (P h.val)
        (historyEvent x (st.history h.val)) δ σ (e h))
    (i : Fin m) (ω : Bool) (n : ℕ) (t A : ℝ)
    (hA : 0 ≤ A) (ht : 0 < t) (hAt : 2*A*t < 1)
    (hp : 0 < farMass UQ (fun h : st.H => c h.val) z i ω n)
    (htp : t ≤ farMass UQ (fun h : st.H => c h.val) z i ω n)
    (hpt : farMass UQ (fun h : st.H => c h.val) z i ω n ≤ 2*t)
    (ha : middleMass UQ (fun h : st.H => c h.val) z i ω n ≤ 1/2)
    (ha' : middleMass UQ (fun h : st.H => c h.val) z i ω n ≤
            A*farMass UQ (fun h : st.H => c h.val) z i ω n)
    (hb : errorMass UQ e i n ≤ farMass UQ (fun h : st.H => c h.val) z i ω n/4) :
    ∃ j : Test m B, j.1 = i ∧ j ∈ varyingTests c st.H ∧
      ∃ sm lg : InductionState (B := B) x P M Ch,
        sm.H ⊆ st.H ∧ lg.H ⊆ st.H ∧ sm.H.card < st.H.card ∧ lg.H.card < st.H.card ∧
        (3*t/4)*(st.H.card : ℝ) ≤ (sm.H.card : ℝ) ∧
        (1-2*A*t)*(st.H.card : ℝ) ≤ (lg.H.card : ℝ) ∧
        varyingTests c sm.H ⊆ (varyingTests c st.H).erase j ∧
        varyingTests c lg.H ⊆ (varyingTests c st.H).erase j ∧
        (∀ h, sm.history h = (j,ω)::st.history h) ∧ lg.history = st.history ∧
        (∀ h : st.H, h.val ∈ lg.H ↔ (gapAt (fun h : st.H => c h.val) z i ω h : ℝ) ≤ (2 : ℝ)^n/2) ∧
        ∀ h ∈ lg.H, (2 : ℝ)^n/8 ≤ if ω then (j.2.val.val : ℝ)-centerVal (c h) i
                                         else centerVal (c h) i-(j.2.val.val : ℝ) := by
  classical
  letI : DecidableEq st.H := Classical.decEq _
  let C : st.H → Fin m → Fin B := fun h => c h.val
  have hI : 0 < Fintype.card st.H := by simpa using Finset.card_pos.mpr st.admissible.1
  let l := (Fintype.card st.H : ℝ)
  have hl : 0 < l := by
    change (0 : ℝ) < Fintype.card st.H
    exact_mod_cast hI
  let F := farCenters C z i ω n
  let D := middleCenters C z i ω n
  let Err := errorCenters e i n
  let Gs := F \ Err
  let Gl := Finset.univ \ D
  let p := farMass UQ C z i ω n
  let a := middleMass UQ C z i ω n
  have ⟨hs₀,hs₁,hs₂,hs₃,hl₁,hl₂,_,_⟩ := reviewed_branch_sizes UQ hUQ hI C z e i ω n hp ha hb
  change Gs.Nonempty at hs₀
  change (3/4)*p*l ≤ (Gs.card : ℝ) at hs₁
  change (Gs.card : ℝ) ≤ l/2 at hs₃
  change (Gl.card : ℝ) = (1-a)*l at hl₁
  change (Gl.card : ℝ) ≤ (1-p)*l at hl₂
  have hGl : (1-2*A*t)*l ≤ (Gl.card : ℝ) := by
    rw [hl₁]
    have hh := mul_le_mul_of_nonneg_left hpt hA
    have ha₀ : a ≤ 2*A*t := ha'.trans (by convert hh using 1 <;> ring)
    exact mul_le_mul_of_nonneg_right (by linarith) hl.le
  have hGl₀ : Gl.Nonempty := Finset.card_pos.mp (by exact_mod_cast
    (show (0 : ℝ) < Gl.card from (mul_pos (by linarith : 0 < 1-2*A*t) hl).trans_le hGl))
  let emb : st.H ↪ I := Function.Embedding.subtype (fun j => j ∈ st.H)
  let S := Gs.map emb
  let L := Gl.map emb
  have hS : S ⊆ st.H := by
    intro h hh
    obtain ⟨g,hg,rfl⟩ := Finset.mem_map.mp hh
    exact g.property
  have hL : L ⊆ st.H := by
    intro h hh
    obtain ⟨g,hg,rfl⟩ := Finset.mem_map.mp hh
    exact g.property
  have hS₀ : S.Nonempty := hs₀.map
  have hL₀ : L.Nonempty := hGl₀.map
  have hlEq : l = (st.H.card : ℝ) := by dsimp [l]; rw [Fintype.card_coe]
  have hSfrac : (S.card : ℝ) ≤ (1/2)*(st.H.card : ℝ) := by
    rw [Finset.card_map, ← hlEq]
    linarith
  have hSsmall : S.card < st.H.card := by
    have h := hSfrac.trans_lt (show (1/2 : ℝ)*st.H.card < (st.H.card : ℝ) by rw [←hlEq]; linarith)
    exact_mod_cast h
  have hLsmall : L.card < st.H.card := by
    rw [← Fintype.card_coe st.H, Finset.card_map]
    have h := hl₂.trans_lt (show (1-p)*l < l by nlinarith [mul_pos hp hl])
    change (Gl.card : ℝ) < (Fintype.card st.H : ℝ) at h
    exact_mod_cast h
  obtain ⟨j,hji,hfar,hnear⟩ := separating_test_from_far_mass UQ hUQ hI C z i ω n hp
  let r : ℝ := (2 : ℝ)^n
  have hR : 0 < r := by dsimp [r]; positivity
  let err (h : I) (a : Fin m) := if hh : h ∈ st.H then e ⟨h,hh⟩ a else 0
  have heProfile : ∀ h ∈ S, IsErrorProfile x (c h) (P h)
      (historyEvent x (st.history h)) δ σ (err h) := by
    intro h hh
    have hH := hS hh
    have heq : err h = e ⟨h,hH⟩ := by funext a; simp [err,hH]
    rw [heq]
    exact hE ⟨h,hH⟩
  have hSfacts (h) (hh : h ∈ S) :
      (r ≤ (gapAt C z i ω ⟨h,hS hh⟩ : ℝ)) ∧ err h j.1 ≤ r/16 := by
    obtain ⟨g,hg,rfl⟩ := Finset.mem_map.mp hh
    have hfar' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hg).1).2
    have hErr : ¬ r/16 < e g i := by
      intro hb
      exact (Finset.mem_sdiff.mp hg).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)
    refine ⟨hfar',?_⟩
    rw [hji]
    simpa [err,emb,Function.Embedding.subtype,g.property] using not_lt.mp hErr
  have hLs (h : st.H) : h.val ∈ L ↔ (gapAt C z i ω h : ℝ) ≤ r/2 := by
    have hMap : h.val ∈ L ↔ h ∈ Gl := by
      constructor
      · intro hh
        obtain ⟨g,hg,heq⟩ := Finset.mem_map.mp hh
        have hh' : g = h := Subtype.ext heq
        exact hh' ▸ hg
      · intro hh
        exact Finset.mem_map.mpr ⟨h,hh,rfl⟩
    rw [hMap]
    simp [Gl,D,middleCenters,r,not_lt]
  have hSmarg (h) (hh : h ∈ S) :
      r/8 ≤ if ω then centerVal (c h) j.1 - (j.2.val.val : ℝ)
                else (j.2.val.val : ℝ) - centerVal (c h) j.1 := by
    simpa only [hji,C] using hfar ⟨h,hS hh⟩ (hSfacts h hh).1
  have hLmarg (h) (hh : h ∈ L) :
      r/8 ≤ if ω then (j.2.val.val : ℝ) - centerVal (c h) i
                else centerVal (c h) i - (j.2.val.val : ℝ) := by
    exact hnear ⟨h,hL hh⟩ ((hLs ⟨h,hL hh⟩).mp hh)
  have hpart : j ∈ varyingTests c st.H := by
    obtain ⟨g,hg⟩ := hS₀
    obtain ⟨h,hh⟩ := hL₀
    have sg := hSmarg g hg
    have sh := hLmarg h hh
    simp only [varyingTests,Finset.mem_univ,Finset.mem_filter,true_and]
    rw [hji] at sg ⊢
    cases ω
    · simp only [Bool.false_eq_true,if_false] at sg sh
      exact ⟨⟨h,hL hh,by linarith⟩,g,hS hg,by linarith⟩
    · simp only [if_true] at sg sh
      exact ⟨⟨g,hS hg,by linarith⟩,h,hL hh,by linarith⟩
  obtain ⟨sm,hsm,hsmHist,hsmU⟩ := extending_child_from_profile st c S hS₀ hS hM hCh
    (1/2) (by norm_num) hSfrac (by simpa using hCh₂) j ω r δ σ hR err heProfile hSmarg
    (fun h hh => (hSfacts h hh).2)
  let lg := st.restrict hM hCh L hL₀ hL
  have hlgU : varyingTests c lg.H ⊆ (varyingTests c st.H).erase j := by
    apply center_constant_sign_varying_exclusion c hL j (!ω)
    intro h hh
    have hm := hLmarg h hh
    rw [hji]
    cases ω <;> simp at hm ⊢ <;> linarith
  refine ⟨j,hji,hpart,sm,lg,by simpa [hsm] using hS, hL,by simpa [hsm] using hSsmall,
    hLsmall,?_,?_,hsmU,hlgU,hsmHist,rfl,hLs,hLmarg⟩
  · rw [hsm,Finset.card_map, ← hlEq]
    have hh := mul_le_mul_of_nonneg_right htp hl.le
    nlinarith
  · change _ ≤ (L.card : ℝ)
    rw [Finset.card_map, ← hlEq]
    exact hGl

end CenterCount
#print axioms CenterCount.actual_unbalanced_children
