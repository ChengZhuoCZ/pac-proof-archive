import CenterAdaptiveBase

-- Source: CenterUnbalancedCertificate

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

structure UnbalancedChildData
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    {x : Row → Fin m → ℕ} {P : I → FiniteLaw Row} {M : ℕ} {Ch : ℝ}
    (st : InductionState (B := B) x P M Ch) (c : I → Fin m → Fin B)
    (z : Fin m → Fin B) (t A : ℝ) (j : Triple m) where
  test : Test m B
  sameCoordinate : test.1 = j.1
  testVarying : test ∈ varyingTests c st.H
  sm : InductionState (B := B) x P M Ch
  lg : InductionState (B := B) x P M Ch
  smSub : sm.H ⊆ st.H
  lgSub : lg.H ⊆ st.H
  smProper : sm.H.card < st.H.card
  lgProper : lg.H.card < st.H.card
  smSize : (3*t/4)*(st.H.card : ℝ) ≤ (sm.H.card : ℝ)
  lgSize : (1-2*A*t)*(st.H.card : ℝ) ≤ (lg.H.card : ℝ)
  smTests : varyingTests c sm.H ⊆ (varyingTests c st.H).erase test
  lgTests : varyingTests c lg.H ⊆ (varyingTests c st.H).erase test
  smHistory : ∀ h, sm.history h = (test,j.2.1)::st.history h
  lgHistory : lg.history = st.history
  lgMembership : ∀ h : st.H, h.val ∈ lg.H ↔
    (gapAt (fun h : st.H => c h.val) z j.1 j.2.1 h : ℝ) ≤ (2 : ℝ)^j.2.2/2
  lgMargin : ∀ h ∈ lg.H, (2 : ℝ)^j.2.2/8 ≤
    if j.2.1 then (test.2.val.val : ℝ)-centerVal (c h) j.1
              else centerVal (c h) j.1-(test.2.val.val : ℝ)

theorem unbalanced_children_data
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    {x : Row → Fin m → ℕ} {P : I → FiniteLaw Row} {M : ℕ} {Ch : ℝ}
    (st : InductionState (B := B) x P M Ch) (c : I → Fin m → Fin B)
    (hM : 0 < M) (hCh : 0 ≤ Ch) (hCh₂ : 1 ≤ Ch*Real.log 2)
    (UQ : FiniteLaw st.H) (hUQ : ∀ h, UQ.w h = (Fintype.card st.H : ℝ)⁻¹)
    (z : Fin m → Fin B) (e : st.H → Fin m → ℝ) (δ σ : ℝ)
    (hE : ∀ h : st.H, IsErrorProfile x (c h.val) (P h.val)
        (historyEvent x (st.history h.val)) δ σ (e h))
    (j : Triple m) (t A : ℝ)
    (hA : 0 ≤ A) (ht : 0 < t) (hAt : 2*A*t < 1)
    (hp : 0 < farMass UQ (fun h : st.H => c h.val) z j.1 j.2.1 j.2.2)
    (htp : t ≤ farMass UQ (fun h : st.H => c h.val) z j.1 j.2.1 j.2.2)
    (hpt : farMass UQ (fun h : st.H => c h.val) z j.1 j.2.1 j.2.2 ≤ 2*t)
    (ha : middleMass UQ (fun h : st.H => c h.val) z j.1 j.2.1 j.2.2 ≤ 1/2)
    (ha' : middleMass UQ (fun h : st.H => c h.val) z j.1 j.2.1 j.2.2 ≤
            A*farMass UQ (fun h : st.H => c h.val) z j.1 j.2.1 j.2.2)
    (hb : errorMass UQ e j.1 j.2.2 ≤ farMass UQ (fun h : st.H => c h.val) z j.1 j.2.1 j.2.2/4) :
    Nonempty (UnbalancedChildData st c z t A j) := by
  obtain ⟨test,hcoord,hvar,sm,lg,hsm,hlg,hsmP,hlgP,hsmS,hlgS,hsmU,hlgU,hsmH,hlgH,hlgMem,hlgMargin⟩ :=
    actual_unbalanced_children st c hM hCh hCh₂ UQ hUQ z e δ σ hE j.1 j.2.1 j.2.2 t A
      hA ht hAt hp htp hpt ha ha' hb
  exact ⟨⟨test,hcoord,hvar,sm,lg,hsm,hlg,hsmP,hlgP,hsmS,hlgS,hsmU,hlgU,hsmH,hlgH,hlgMem,hlgMargin⟩⟩

open scoped Classical in
theorem unbalanced_certificate_from_child_data
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    {x : Row → Fin m → ℕ} {P : I → FiniteLaw Row} {M : ℕ} {Ch : ℝ}
    (st : InductionState (B := B) x P M Ch) (c : I → Fin m → Fin B)
    (hM : 0 < M) (hCh : 0 ≤ Ch)
    (UQ : FiniteLaw st.H) (hUQ : ∀ h, UQ.w h = (Fintype.card st.H : ℝ)⁻¹)
    (z : Fin m → Fin B) (A t α δ σ c₂ : ℝ) (k q : ℕ)
    (hk : Ch * Real.log M ≤ (k : ℝ))
    (W : Finset (Triple m)) (hWsub : W ⊆ tripleSet m (B+1))
    (hw : ∀ j ∈ W, 0 ≤ tripleWeight j) (hW : 0 < ∑ j ∈ W, tripleWeight j)
    (hδ : 0 ≤ δ) (hc₂ : 0 < c₂) (ht : 0 < t) (hl : 1 ≤ st.H.card)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hAt : 2*A*t < 1)
    (hcoreShrink : 2*A*posPow t (1/2) ≤ 1/2)
    (hGain : 2*A*t ≤ posPow t α/4) (hA : 0 ≤ A)
    (hErr₁ : (4*A+2)*posPow t (1/2) ≤ (1/8)*posPow t α)
    (hErr₂ : 2*((2048/3)/c₂)*δ ≤ 1/8)
    (hBucket : c₂*σ ≤ (∑ j ∈ W, tripleWeight j)*posPow t α)
    (child : ∀ j : W, UnbalancedChildData st c z t A j.val)
    (hLargeMass : ∀ j : W, middleMass UQ (fun h : st.H => c h.val) z j.val.1 j.val.2.1 j.val.2.2 ≤ 2*A*t)
    (hTable : ∀ (h : I) (S : Finset (Test m B × Bool)), S.card ≤ 2*k →
      let E := signedEvent x S
      ((8 : ℝ)^(2*k))⁻¹ ≤ weightMass (P h) E → ∃ e, IsErrorProfile x (c h) (P h) E δ σ e)
    (hTail : (∑ S ∈ (varyingTests c st.H).powersetCard k, potentialTerm x P st.H
      (fun h => historyEvent x (st.history h)) (varyingTests c st.H) S k (q+1)) ≤ (1/2)^k)
    (hTailNum : 2*((1:ℝ)/2)^k ≤ (1/8)*posPow st.H.card α*posPow t α)
    (hBad : statePotential c k (q+1) st < posPow st.H.card α)
    (hSmaller : ∀ st' : InductionState (B := B) x P M Ch, st'.H.card < st.H.card →
      posPow st'.H.card α ≤ statePotential c k (q+1) st') :
    ∃ (b a : InductionState (B := B) x P M Ch) (g : ℝ),
      b.H.card < st.H.card ∧ a.H.card < st.H.card ∧ 0 < g ∧
      posPow st.H.card α + g ≤ posPow b.H.card α + posPow a.H.card α ∧
      statePotential c k (q+1) b + statePotential c k (q+1) a ≤
        statePotential c k (q+1) st + (3/4)*g := by
  classical
  let Q := bucketLaw W tripleWeight hw hW
  let Fail (h : I) (j : W) := if h ∉ (child j).lg.H then (1 : ℝ) else 0
  have hFail (j : W) : UQ.E (fun h : st.H => Fail h.val j) ≤ 2*A*t := by
    have heq : (fun h : st.H => Fail h.val j) = (fun h : st.H =>
        if (2 : ℝ)^j.val.2.2/2 < (gapAt (fun h : st.H => c h.val) z j.val.1 j.val.2.1 h : ℝ)
          then (1 : ℝ) else 0) := by
      funext h
      simp only [Fail,(child j).lgMembership,not_le]
    rw [heq]
    exact hLargeMass j
  have hUQ' (i : st.H) : UQ.w i = (st.H.card : ℝ)⁻¹ := by simpa only [Fintype.card_coe] using hUQ i
  obtain ⟨Hcore,hCore,hCorene,hCoreSize,hCoreFail⟩ := actual_deterministic_core st.H st.admissible.1 UQ Q
    hUQ' Fail (fun _ _ => by unfold Fail; split <;> norm_num) A t ht hcoreShrink hFail
  let cs := st.restrict hM hCh Hcore hCorene hCore
  let F := statePotential c k (q+1) st
  let Fc := statePotential c k (q+1) cs
  let base := posPow st.H.card α
  let b := posPow t (1/2)
  let zpow := posPow t α
  have hL : (0 : ℝ) < st.H.card := by exact_mod_cast Finset.card_pos.mpr st.admissible.1
  have hF : 0 ≤ F := (by norm_num : (0:ℝ)≤1).trans (state_potential_one c k (q+1) st hM hCh hk)
  have hρ : 0 < 1-2*A*b := by dsimp [b]; linarith
  have hρ' : 1-2*A*b ≤ 1 := by
    have hb : 0 ≤ b := by unfold b posPow; positivity
    nlinarith [mul_nonneg hA hb]
  have hFc : (1-2*A*b)*F ≤ Fc := by
    by_cases heq : Hcore = st.H
    · have hEq : Fc = F := by
        change potential x P Hcore (fun i => historyEvent x (st.history i))
          (varyingTests c Hcore) k (q+1) =
          potential x P st.H (fun i => historyEvent x (st.history i))
            (varyingTests c st.H) k (q+1)
        rw [heq]
      rw [hEq]
      nlinarith [mul_le_mul_of_nonneg_right hρ' hF]
    · have hc : Hcore.card < st.H.card := Finset.card_lt_card ((Finset.ssubset_iff_subset_ne).mpr ⟨hCore,heq⟩)
      exact core_goal_dominates hα hα' hL hρ hρ' hCoreSize hBad.le (hSmaller cs hc)
  obtain ⟨witness⟩ := choose_witness_profiles_before_split c st hM hCh hk δ σ hTable Hcore
    hCore
  let parent S := witnessSet x P st.H (fun i => historyEvent x (st.history i))
    (varyingTests c st.H) S k
  let core S := witnessSet x P Hcore (fun i => historyEvent x (st.history i))
    (varyingTests c Hcore) S k
  have hCov (S) : core S ⊆ parent S :=
    witnessSet_mono x P k hCore (varyingTests_mono c hCore) (fun _ _ => Finset.Subset.rfl)
  let badSide (j : W) (S : Finset (Test m B)) (v : Test m B → Bool) : Prop :=
    ∃ (hS : S.card < k) (hv : v ∈ parent S), (witness S hS v hv).h ∉ (child j).lg.H
  let badError (j : W) (S : Finset (Test m B)) (v : Test m B → Bool) : Prop :=
    ∃ (hS : S.card < k) (hv : v ∈ parent S), (2 : ℝ)^j.val.2.2/16 < (witness S hS v hv).profile j.val.1
  have hSideEq (j : W) (S : Finset (Test m B)) (hS : S.card < k)
      (v : Test m B → Bool) (hv : v ∈ parent S) :
      badSide j S v ↔ (witness S hS v hv).h ∉ (child j).lg.H :=
    ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨hS,hv,h⟩⟩
  have hErrEq (j : W) (S : Finset (Test m B)) (hS : S.card < k)
      (v : Test m B → Bool) (hv : v ∈ parent S) :
      badError j S v ↔ (2 : ℝ)^j.val.2.2/16 < (witness S hS v hv).profile j.val.1 :=
    ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨hS,hv,h⟩⟩
  have hzpow : 0 ≤ zpow := by unfold zpow posPow; positivity
  have hb : 0 ≤ b := by unfold b posPow; positivity
  let η₂ := ((2048/3)/c₂)*δ*zpow
  have hη₂ : 0 ≤ η₂ := by dsimp [η₂]; positivity
  have hExp := asymmetric_proof_from_witness_failures x P Q
    (E := fun h => historyEvent x (st.history h)) hCore (varyingTests_mono c hCore)
    (fun j => (child j).sm.H) (fun j => (child j).lg.H)
    (fun j i => historyEvent x ((child j).sm.history i))
    (fun j => varyingTests c (child j).sm.H) (fun j => varyingTests c (child j).lg.H)
    (fun j => (child j).test) (fun j => j.val.2.1) k q b η₂ (add_nonneg hb hη₂)
    badSide badError (fun j => (child j).smSub) (fun j => (child j).lgSub)
    (fun j h _ => by
      change historyEvent x ((child j).sm.history h) ⊆ historyEvent x (st.history h)
      rw [(child j).smHistory h]
      exact history_append_narrows x _ _ _)
    (fun j => (child j).testVarying) (fun j => (child j).smTests) (fun j => (child j).lgTests)
    (fun j h _ r hr => by
      change r ∈ historyEvent x ((child j).sm.history h) at hr
      rw [(child j).smHistory h] at hr
      exact history_append_realizes x _ _ _ hr)
  have hGood : ∀ (j : W) S v, (child j).test ∉ S → S.card < k → v ∈ core S →
      ¬badSide j S v → ¬badError j S v →
      setSign (child j).test (!j.val.2.1) v ∈ parent (insert (child j).test S) := by
    intro j S v hjS hS hv hbad herror
    have hv' := hCov S hv
    let w := witness S hS v hv'
    have hm : w.h ∈ (child j).lg.H := not_not.mp (fun hh => hbad ((hSideEq j S hS v hv').mpr hh))
    have he' : w.profile (child j).test.1 ≤ (2 : ℝ)^j.val.2.2/16 := by
      rw [(child j).sameCoordinate]
      exact not_lt.mp (fun hh => herror ((hErrEq j S hS v hv').mpr hh))
    have hh : (2 : ℝ)^j.val.2.2/8 ≤ if !j.val.2.1 then
        centerVal (c w.h) (child j).test.1-((child j).test.2.val.val : ℝ)
        else ((child j).test.2.val.val : ℝ)-centerVal (c w.h) (child j).test.1 := by
      rw [(child j).sameCoordinate]
      have hh := (child j).lgMargin w.h hm
      cases hω : j.val.2.1 <;> simpa [hω] using hh
    have hA : S ⊆ varyingTests c st.H := by
      simp only [parent,witnessSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv'
      exact hv'.1
    exact extend_good_large_witness x P c st.H st.history (varyingTests c st.H) S k w.hActive
      hA v (witness_canonical hv') (child j).testVarying hjS (!j.val.2.1) _
      δ σ (by positivity) hh he' w.hProfile w.hMass
  specialize hExp hGood
  have hSide : ∀ S, S.card < k → ∀ v ∈ core S, Q.E (fun j => @ite ℝ (badSide j S v) (Classical.propDecidable _) 1 0) ≤ b := by
    intro S hS v hv
    have hv' := hCov S hv
    let w := witness S hS v hv'
    have hw' := hCoreFail w.h (w.hPrefer hv)
    have hEq (j : W) : badSide j S v ↔ w.h ∉ (child j).lg.H := hSideEq j S hS v hv'
    simpa only [hEq,Fail] using hw'
  have hRad : ∀ S, S.card < k → ∀ v ∈ core S, Q.E (fun j => @ite ℝ (badError j S v) (Classical.propDecidable _) 1 0) ≤ η₂ := by
    intro S hS v hv
    have hv' := hCov S hv
    let w := witness S hS v hv'
    have hEq (j : W) : badError j S v ↔ (2 : ℝ)^j.val.2.2/16 < w.profile j.val.1 :=
      hErrEq j S hS v hv'
    simp only [hEq]
    exact witness_profile_bucket_failure W hWsub hw hW w.profile (fun i => (w.hProfile.1 i).1)
      δ σ c₂ zpow hδ hc₂ w.hProfile.2.1 hBucket
  specialize hExp hSide hRad
  have hLhs :
      (fun j => potential x P (child j).sm.H (fun h => historyEvent x ((child j).sm.history h))
          (varyingTests c (child j).sm.H) k (q+1) +
        potential x P (child j).lg.H (fun h => historyEvent x (st.history h))
          (varyingTests c (child j).lg.H) k (q+1)) =
      (fun j => statePotential c k (q+1) (child j).sm +
        statePotential c k (q+1) (child j).lg) := by
    funext j
    unfold statePotential
    rw [(child j).lgHistory]
  rw [hLhs] at hExp
  change Q.E (fun j => statePotential c k (q+1) (child j).sm +
      statePotential c k (q+1) (child j).lg) ≤ F + 2*(F-Fc) + 2*(b+η₂)*F + 2*_ at hExp
  let g := (1/2)*base*zpow
  have hg : 0 < g := by unfold g base zpow posPow; positivity
  have hLower (j : W) : base+g ≤
      posPow (child j).sm.H.card α + posPow (child j).lg.H.card α :=
    unbalanced_goal_lower hα hα' hL ht (by positivity) hAt (by convert (child j).smSize using 1 <;> ring) (child j).lgSize hGain
  have hUpper : Q.E (fun j => statePotential c k (q+1) (child j).sm +
      statePotential c k (q+1) (child j).lg) ≤ F+(3/4)*g := by
    have hU := asymmetric_upper_with_core Q _ hFc hExp
    have hε₁ : (4*A+2)*b ≤ (1/8)*zpow := hErr₁
    have hε₂ : 2*η₂ ≤ (1/8)*zpow := by dsimp [η₂]; nlinarith [mul_le_mul_of_nonneg_right hErr₂ hzpow]
    have hε := mul_le_mul_of_nonneg_right
      (show 1+(4*A+2)*b+2*η₂ ≤ 1+zpow/4 by linarith) hF
    change F < base at hBad
    have hF' := mul_le_mul_of_nonneg_left hBad.le (show 0 ≤ zpow/4 by positivity)
    change 2*((1:ℝ)/2)^k ≤ (1/8)*base*zpow at hTailNum
    dsimp [g]
    have hε' : F*(1+(4*A+2)*b+2*((2048/3)/c₂*δ)*zpow) ≤
        (1+zpow/4)*F := by
      dsimp only [η₂] at hε
      linarith only [hε, (show
        F*(1+(4*A+2)*b+2*((2048/3)/c₂*δ)*zpow) =
          (1+(4*A+2)*b+2*(((2048/3)/c₂*δ)*zpow))*F by ring)]
    nlinarith only [hU,hε',hF',hTail,hTailNum]
  exact expected_certificate (fun st => st.H.card) (statePotential c k (q+1))
    (fun st => posPow st.H.card α) st Q (fun j => (child j).sm) (fun j => (child j).lg) g hg
    (fun j => (child j).smProper) (fun j => (child j).lgProper) hLower hUpper

end CenterCount
#print axioms CenterCount.unbalanced_children_data
#print axioms CenterCount.unbalanced_certificate_from_child_data

-- Source: CenterConcreteBalanced

open scoped BigOperators Classical
namespace CenterCount
open CriticalEntropy

/-- Map a set of active centers back to the parent index type, with no
cardinality change. -/
noncomputable def activeFinset {I : Type*} {H : Finset I} (G : Finset H) : Finset I :=
  G.map ⟨Subtype.val, Subtype.val_injective⟩

theorem activeFinset_card {I : Type*} {H : Finset I} (G : Finset H) :
    (activeFinset G).card = G.card := Finset.card_map _

theorem activeFinset_mem {I : Type*} {H : Finset I} {G : Finset H} {h : I}
    (hh : h ∈ activeFinset G) : ∃ u ∈ G, u.val = h := by
  unfold activeFinset at hh
  exact Finset.mem_map.mp hh

theorem activeFinset_subset {I : Type*} {H : Finset I} (G : Finset H) :
    activeFinset G ⊆ H := by
  intro h hh
  obtain ⟨u, hu, rfl⟩ := activeFinset_mem hh
  exact u.property

private theorem activeFinset_nonempty {I : Type*} {H : Finset I} {G : Finset H}
    (hG : G.Nonempty) : (activeFinset G).Nonempty := by
  rw [← Finset.card_pos, activeFinset_card]
  exact Finset.card_pos.mpr hG

/-- Choose the separating test and build the actual two admissible children.
The small child is Far minus Err; the other is the complement of Mid minus Err. -/
theorem balanced_actual_children
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    {x : Row → Fin m → ℕ} {P : I → FiniteLaw Row} {M : ℕ} {Ch : ℝ}
    (s : InductionState (B := B) x P M Ch) (c : I → Fin m → Fin B)
    (z : Fin m → Fin B) (e : I → Fin m → ℝ) (Q : FiniteLaw s.H)
    (hQ : ∀ h, Q.w h = (Fintype.card s.H : ℝ)⁻¹)
    (i : Fin m) (ω : Bool) (n : ℕ) (t₀ δ σ : ℝ)
    (hM : 0 < M) (hCh : 0 ≤ Ch) (ht₀ : 0 < t₀) (ht₁ : t₀ < 1)
    (hpay₀ : 1 ≤ Ch * Real.log (1/(1/2:ℝ)))
    (hpay₁ : 1 ≤ Ch * Real.log (1/(1-t₀)))
    (hprofile : ∀ h ∈ s.H, IsErrorProfile x (c h) (P h)
      (historyEvent x (s.history h)) δ σ (e h))
    (ht : t₀ ≤ farMass Q (fun h : s.H => c h.val) z i ω n)
    (ha : middleMass Q (fun h : s.H => c h.val) z i ω n ≤ 1/2)
    (hb : errorMass Q (fun h : s.H => e h.val) i n ≤
      farMass Q (fun h : s.H => c h.val) z i ω n/4) :
    ∃ (j : Test m B) (u v : InductionState (B := B) x P M Ch),
      u.H ⊆ s.H ∧ v.H ⊆ s.H ∧ u.H.card < s.H.card ∧ v.H.card < s.H.card ∧
      (3*t₀/4)*(s.H.card : ℝ) ≤ u.H.card ∧ (3/8:ℝ)*(s.H.card : ℝ) ≤ v.H.card ∧
      j ∈ varyingTests c s.H ∧
      varyingTests c u.H ⊆ (varyingTests c s.H).erase j ∧
      varyingTests c v.H ⊆ (varyingTests c s.H).erase j ∧
      (∀ h, u.history h = (j,ω)::s.history h) ∧
      (∀ h, v.history h = (j,!ω)::s.history h) := by
  classical
  letI : DecidableEq s.H := Classical.decEq _
  let C := fun h : s.H => c h.val
  let E := fun h : s.H => e h.val
  let p := farMass Q C z i ω n
  let r := (2:ℝ)^n
  let Sm := farCenters C z i ω n \ errorCenters E i n
  let Lg := ((Finset.univ : Finset s.H) \ middleCenters C z i ω n) \ errorCenters E i n
  let G := activeFinset Sm
  let K := activeFinset Lg
  have hCard : Fintype.card s.H = s.H.card := Fintype.card_coe _
  have hI : 0 < Fintype.card s.H := by rw [hCard]; exact Finset.card_pos.mpr s.admissible.1
  have hl : 0 < (s.H.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr s.admissible.1)
  have hp : 0 < p := ht₀.trans_le ht
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨hSm, hSmLow, _, hSmHigh, _, _, hLgLow, hLgHigh⟩ :=
    reviewed_branch_sizes Q hQ hI C z E i ω n hp ha hb
  change (3/4:ℝ)*p*(Fintype.card s.H : ℝ) ≤ Sm.card at hSmLow
  change (Sm.card : ℝ) ≤ (Fintype.card s.H : ℝ)/2 at hSmHigh
  change (3/8:ℝ)*(Fintype.card s.H : ℝ) ≤ Lg.card at hLgLow
  change (Lg.card : ℝ) ≤ (1-p)*(Fintype.card s.H : ℝ) at hLgHigh
  rw [hCard] at hSmLow hSmHigh hLgLow hLgHigh
  have hG : G.Nonempty := activeFinset_nonempty hSm
  have hK : K.Nonempty := activeFinset_nonempty (Finset.card_pos.mp (Nat.cast_pos.mp
    ((show 0 < (3/8:ℝ)*(s.H.card : ℝ) by positivity).trans_le hLgLow)))
  have hGsub : G ⊆ s.H := activeFinset_subset Sm
  have hKsub : K ⊆ s.H := activeFinset_subset Lg
  have hGlo : (3*t₀/4)*(s.H.card : ℝ) ≤ G.card := by
    change _ ≤ ((activeFinset Sm).card : ℝ)
    rw [activeFinset_card]
    have hh := mul_le_mul_of_nonneg_right (show t₀ ≤ p from ht) hl.le
    calc
      _ = (3/4:ℝ)*(t₀*(s.H.card : ℝ)) := by ring
      _ ≤ (3/4:ℝ)*(p*(s.H.card : ℝ)) := mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = (3/4:ℝ)*p*(s.H.card : ℝ) := by ring
      _ ≤ _ := hSmLow
  have hKlo : (3/8:ℝ)*(s.H.card : ℝ) ≤ K.card := by
    change _ ≤ ((activeFinset Lg).card : ℝ)
    rwa [activeFinset_card]
  have hGhi : (G.card : ℝ) ≤ (1/2:ℝ)*s.H.card := by
    change ((activeFinset Sm).card : ℝ) ≤ _
    rw [activeFinset_card]
    linarith only [hSmHigh]
  have hKhi : (K.card : ℝ) ≤ (1-t₀)*s.H.card := by
    change ((activeFinset Lg).card : ℝ) ≤ _
    rw [activeFinset_card]
    exact hLgHigh.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left ht 1) hl.le)
  obtain ⟨j,hji,hFar,hNear⟩ := separating_test_from_far_mass Q hQ hI C z i ω n hp
  have hGdata (h : I) (hh : h ∈ G) :
      (r/8 ≤ if ω then centerVal (c h) j.1 - (j.2.val.val : ℝ)
                    else (j.2.val.val : ℝ) - centerVal (c h) j.1) ∧ e h j.1 ≤ r/16 := by
    obtain ⟨u,hu,rfl⟩ := activeFinset_mem hh
    have hy := Finset.mem_sdiff.mp hu
    have hf : r ≤ (gapAt C z i ω u : ℝ) := (Finset.mem_filter.mp hy.1).2
    have he : e u.val i ≤ r/16 := by
      apply le_of_not_gt
      intro he
      exact hy.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    exact ⟨by simpa only [hji] using hFar u hf, by simpa only [hji] using he⟩
  have hKdata (h : I) (hh : h ∈ K) :
      (r/8 ≤ if !ω then centerVal (c h) j.1 - (j.2.val.val : ℝ)
                     else (j.2.val.val : ℝ) - centerVal (c h) j.1) ∧ e h j.1 ≤ r/16 := by
    obtain ⟨u,hu,rfl⟩ := activeFinset_mem hh
    have hy := Finset.mem_sdiff.mp hu
    have hm := (Finset.mem_sdiff.mp hy.1).2
    have hf : (gapAt C z i ω u : ℝ) ≤ r/2 := by
      apply le_of_not_gt
      intro he
      exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    have he : e u.val i ≤ r/16 := by
      apply le_of_not_gt
      intro he
      exact hy.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    refine ⟨?_,by simpa only [hji] using he⟩
    have hh := hNear u hf
    cases ω <;> simpa [hji] using hh
  have hj : j ∈ varyingTests c s.H := by
    obtain ⟨g,hg⟩ := hG
    obtain ⟨h,hh⟩ := hK
    have hg' := (hGdata g hg).1
    have hh' := (hKdata h hh).1
    simp only [varyingTests, Finset.mem_filter, Finset.mem_univ, true_and]
    cases ω
    · simp at hg' hh'
      exact ⟨⟨h,hKsub hh,by linarith⟩,g,hGsub hg,by linarith⟩
    · simp at hg' hh'
      exact ⟨⟨g,hGsub hg,by linarith⟩,h,hKsub hh,by linarith⟩
  obtain ⟨u,hu,huHist,huTests⟩ := extending_child_from_profile s c G hG hGsub
    hM hCh (1/2) (by norm_num) hGhi hpay₀ j ω r δ σ hr
    e (fun h hh => hprofile h (hGsub hh))
    (fun h hh => (hGdata h hh).1) (fun h hh => (hGdata h hh).2)
  obtain ⟨v,hv,hvHist,hvTests⟩ := extending_child_from_profile s c K hK hKsub
    hM hCh (1-t₀) (by linarith) hKhi hpay₁ j (!ω) r δ σ hr
    e (fun h hh => hprofile h (hKsub hh))
    (fun h hh => (hKdata h hh).1) (fun h hh => (hKdata h hh).2)
  refine ⟨j,u,v,by rwa [hu],by rwa [hv],?_,?_,by rwa [hu],by rwa [hv],hj,
    huTests,hvTests,huHist,hvHist⟩
  · rw [hu]
    exact Nat.cast_lt.mp (hGhi.trans_lt (by linarith))
  · rw [hv]
    exact Nat.cast_lt.mp (hKhi.trans_lt (by linarith only [mul_pos ht₀ hl,
      show (1-t₀)*(s.H.card : ℝ) = s.H.card-t₀*(s.H.card : ℝ) by ring]))

/-- The balanced alternative of the exact strong-induction certificate. -/
theorem balanced_state_certificate
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    {x : Row → Fin m → ℕ} {P : I → FiniteLaw Row} {M : ℕ} {Ch : ℝ}
    (s : InductionState (B := B) x P M Ch) (c : I → Fin m → Fin B)
    (z : Fin m → Fin B) (e : I → Fin m → ℝ) (Q : FiniteLaw s.H)
    (hQ : ∀ h, Q.w h = (Fintype.card s.H : ℝ)⁻¹)
    (i : Fin m) (ω : Bool) (n k q : ℕ) (t₀ δ σ α : ℝ)
    (hM : 0 < M) (hCh : 0 ≤ Ch) (ht₀ : 0 < t₀) (ht₁ : t₀ < 1)
    (hpay₀ : 1 ≤ Ch*Real.log (1/(1/2:ℝ))) (hpay₁ : 1 ≤ Ch*Real.log (1/(1-t₀)))
    (hprofile : ∀ h ∈ s.H, IsErrorProfile x (c h) (P h)
      (historyEvent x (s.history h)) δ σ (e h))
    (ht : t₀ ≤ farMass Q (fun h : s.H => c h.val) z i ω n)
    (ha : middleMass Q (fun h : s.H => c h.val) z i ω n ≤ 1/2)
    (hb : errorMass Q (fun h : s.H => e h.val) i n ≤
      farMass Q (fun h : s.H => c h.val) z i ω n/4)
    (hα : 0 ≤ α) (hbase : 3/2 ≤ posPow (3*t₀/4) α + posPow (3/8) α)
    (hq : q ≠ 0) (hk : 3 ≤ k) (hkBudget : Ch*Real.log M ≤ (k:ℝ))
    (hTail : (∑ S ∈ (varyingTests c s.H).powersetCard k,
      potentialTerm x P s.H (fun h => historyEvent x (s.history h))
        (varyingTests c s.H) S k q) ≤ (1/2)^k) :
    ∃ u v : InductionState (B := B) x P M Ch,
      u.H.card < s.H.card ∧ v.H.card < s.H.card ∧
      (3/2)*posPow (s.H.card : ℝ) α ≤ posPow (u.H.card : ℝ) α + posPow (v.H.card : ℝ) α ∧
      statePotential c k q u + statePotential c k q v ≤ (5/4)*statePotential c k q s ∧
      0 ≤ statePotential c k q s := by
  obtain ⟨j,u,v,hu,hv,huLT,hvLT,huLo,hvLo,hj,huTests,hvTests,huHist,hvHist⟩ :=
    balanced_actual_children s c z e Q hQ i ω n t₀ δ σ hM hCh ht₀ ht₁ hpay₀ hpay₁ hprofile ht ha hb
  have hl : 0 < (s.H.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr s.admissible.1)
  have hgoal := balanced_goal_lower hα hl (show 0 < 3*t₀/4 by positivity)
    (show 0 < (3/8:ℝ) by norm_num) huLo hvLo hbase
  have hOne := state_potential_one c k q s hM hCh hkBudget
  have hUe (h) (hh : h ∈ u.H) :
      historyEvent x (u.history h) ⊆ historyEvent x (s.history h) := by
    rw [huHist h]
    exact history_append_narrows x (s.history h) j ω
  have hVe (h) (hh : h ∈ v.H) :
      historyEvent x (v.history h) ⊆ historyEvent x (s.history h) := by
    rw [hvHist h]
    exact history_append_narrows x (s.history h) j (!ω)
  have hUs (h) (hh : h ∈ u.H) (r) (hr : r ∈ historyEvent x (u.history h)) :
      strictTest x j ω r := by
    rw [huHist h] at hr
    exact history_append_realizes x (s.history h) j ω hr
  have hVs (h) (hh : h ∈ v.H) (r) (hr : r ∈ historyEvent x (v.history h)) :
      strictTest x j (!ω) r := by
    rw [hvHist h] at hr
    exact history_append_realizes x (s.history h) j (!ω) hr
  refine ⟨u,v,huLT,hvLT,hgoal,?_,by linarith⟩
  change _ ≤ (5/4)*potential x P s.H (fun h => historyEvent x (s.history h))
    (varyingTests c s.H) k q
  cases ω
  · exact balanced_actual_upper x P k q hq hu hv hUe hVe hj huTests hvTests hUs hVs hk hOne hTail
  · rw [add_comm]
    exact balanced_actual_upper x P k q hq hv hu hVe hUe hj hvTests huTests hVs hUs hk hOne hTail

/-- Consumer of the nonempty balanced bucket returned by `geometric_bucket`.
The weighted bucket bound is not needed in the balanced alternative. -/
theorem balanced_state_certificate_of_bucket
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    {x : Row → Fin m → ℕ} {P : I → FiniteLaw Row} {M : ℕ} {Ch : ℝ}
    (s : InductionState (B := B) x P M Ch) (c : I → Fin m → Fin B)
    (z : Fin m → Fin B) (e : I → Fin m → ℝ) (Q : FiniteLaw s.H)
    (hQ : ∀ h, Q.w h = (Fintype.card s.H : ℝ)⁻¹)
    (W : Finset (Triple m)) (N k q : ℕ) (t₀ δ σ α A : ℝ)
    (hM : 0 < M) (hCh : 0 ≤ Ch) (ht₀ : 0 < t₀) (ht₁ : t₀ < 1)
    (hpay₀ : 1 ≤ Ch*Real.log (1/(1/2:ℝ))) (hpay₁ : 1 ≤ Ch*Real.log (1/(1-t₀)))
    (hprofile : ∀ h ∈ s.H, IsErrorProfile x (c h) (P h)
      (historyEvent x (s.history h)) δ σ (e h))
    (hW : W.Nonempty) (hbal : t₀ ≤ bucketT N)
    (hBucket : ∀ j ∈ W,
      let p := farMass Q (fun h : s.H => c h.val) z j.1 j.2.1 j.2.2
      let a := middleMass Q (fun h : s.H => c h.val) z j.1 j.2.1 j.2.2
      let b := errorMass Q (fun h : s.H => e h.val) j.1 j.2.2
      0 < p ∧ bucketT N ≤ p ∧ p < 2*bucketT N ∧
        p ≤ a ∧ a ≤ 1/2 ∧ a ≤ A*p ∧ b ≤ p/4)
    (hα : 0 ≤ α) (hbase : 3/2 ≤ posPow (3*t₀/4) α + posPow (3/8) α)
    (hq : q ≠ 0) (hk : 3 ≤ k) (hkBudget : Ch*Real.log M ≤ (k:ℝ))
    (hTail : (∑ S ∈ (varyingTests c s.H).powersetCard k,
      potentialTerm x P s.H (fun h => historyEvent x (s.history h))
        (varyingTests c s.H) S k q) ≤ (1/2)^k) :
    ∃ u v : InductionState (B := B) x P M Ch,
      u.H.card < s.H.card ∧ v.H.card < s.H.card ∧
      (3/2)*posPow (s.H.card : ℝ) α ≤ posPow (u.H.card : ℝ) α + posPow (v.H.card : ℝ) α ∧
      statePotential c k q u + statePotential c k q v ≤ (5/4)*statePotential c k q s ∧
      0 ≤ statePotential c k q s := by
  obtain ⟨j,hj⟩ := hW
  obtain ⟨_,ht,_,_,ha,_,hb⟩ := hBucket j hj
  exact balanced_state_certificate s c z e Q hQ j.1 j.2.1 j.2.2 k q t₀ δ σ α
    hM hCh ht₀ ht₁ hpay₀ hpay₁ hprofile (hbal.trans ht) ha hb hα hbase hq hk hkBudget hTail

end CenterCount
#print axioms CenterCount.balanced_actual_children
#print axioms CenterCount.balanced_state_certificate
#print axioms CenterCount.balanced_state_certificate_of_bucket

-- Source: CenterStateInductionMain

open scoped BigOperators
namespace CenterCount
open CriticalEntropy FiniteLaw

theorem center_state_induction
    {Row I : Type*} [Fintype Row] [Fintype I] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) (c : I → Fin m → Fin B)
    (M k q : ℕ) (Ch A t₀ α δ σ : ℝ)
    (hM : 32 ≤ M) (hI : Fintype.card I ≤ M)
    (hCh : 0 ≤ Ch) (hCh₂ : 2 ≤ Ch*Real.log 2)
    (hPay : 1 ≤ Ch*Real.log (1/(1-t₀))) (hA : 20 ≤ A)
    (ht₀ : 0 < t₀) (ht₀' : t₀ < 1/(4*A)) (ht₀B : t₀ < 1)
    (hα : 0 < α) (hα' : α ≤ 1/4)
    (hBalanced : 3/2 ≤ posPow (3*t₀/4) α + posPow (3/8) α)
    (hT₀₁ : 2*A*posPow t₀ (3/4) ≤ 1/4)
    (hT₀₂ : 2*A*posPow t₀ (1/2) ≤ 1/2)
    (hT₀₃ : (4*A+2)*posPow t₀ (1/4) ≤ 1/8)
    (hδ : 0 ≤ δ) (hσ : 0 < σ)
    (hδ₁ : 4*(2048/3)*δ ≤ 1/128)
    (hδ₂ : 2*((2048/3)/((1-Real.exp (-(3/4)*Real.log 2))/256))*δ ≤ 1/8)
    (hk : 3 ≤ k) (hkBudget : Ch*Real.log M ≤ (k : ℝ))
    (hSep : ∀ i j, i ≠ j → σ/2 ≤
      (∑ a, (centerVal (c i) a - centerVal (c j) a)^2)/(m : ℝ))
    (hTable : ∀ (h : I) (S : Finset (Test m B × Bool)), S.card ≤ 2*k →
      let E := signedEvent x S
      ((8 : ℝ)^(2*k))⁻¹ ≤ weightMass (P h) E → ∃ e, IsErrorProfile x (c h) (P h) E δ σ e)
    (hTail : ∀ s : InductionState (B := B) x P M Ch,
      (∑ S ∈ (varyingTests c s.H).powersetCard k,
        potentialTerm x P s.H (fun h => historyEvent x (s.history h))
          (varyingTests c s.H) S k (q+1)) ≤ (1/2)^k) :
    ∀ s : InductionState (B := B) x P M Ch,
      posPow s.H.card α ≤ statePotential c k (q+1) s := by
  classical
  have hMp : 0 < M := by omega
  have hα₁ : α ≤ 1 := by linarith
  have hA₀ : 0 ≤ A := by linarith
  have hAp : 0 < A := by linarith
  refine induction_from_certificates (fun s => s.H.card) (statePotential c k (q+1))
    (fun s => posPow s.H.card α) (fun s h => state_potential_base c k (q+1) s hMp hCh hkBudget α h) ?_
  intro s hSize hBad hInd
  change 1 < s.H.card at hSize
  have hSize₁ : 1 ≤ s.H.card := hSize.le
  have hcard : 2 ≤ Fintype.card s.H := by simpa only [Fintype.card_coe] using (show 2 ≤ s.H.card by omega)
  have hcard₀ : 0 < Fintype.card s.H := by omega
  let UQ : FiniteLaw s.H := uniform hcard₀
  have hUQ (h : s.H) : UQ.w h = (Fintype.card s.H : ℝ)⁻¹ := rfl
  have hProf := state_history_profile c s hMp hCh hkBudget δ σ hTable
  let e (h : I) : Fin m → ℝ := if hh : h ∈ s.H then Classical.choose (hProf h hh) else fun _ => 0
  have hE (h) (hh : h ∈ s.H) :
      IsErrorProfile x (c h) (P h) (historyEvent x (s.history h)) δ σ (e h) := by
    simpa [e,hh] using Classical.choose_spec (hProf h hh)
  have haSep : ∀ i j : s.H, i ≠ j → σ/2 ≤
      (∑ a, (centerVal (c i.val) a - centerVal (c j.val) a)^2)/(m : ℝ) := by
    exact fun i j hij => hSep i.val j.val (fun h => hij (Subtype.ext h))
  obtain ⟨z,n,W,hWne,hWsub,hWpt,hHeavy⟩ := geometric_bucket UQ
    (fun h : s.H => c h.val) (fun h : s.H => e h.val) σ δ α A hσ hα' hA hcard hUQ haSep
    (fun h i => ((hE h.val h.property).1 i).1) (fun h => (hE h.val h.property).2.1) hδ₁
  let t := bucketT n
  have ht : 0 < t := bucket_pos n
  by_cases hBal : t₀ ≤ t
  · left
    have hPay₀ : 1 ≤ Ch*Real.log (1/(1/2:ℝ)) := by norm_num; linarith
    exact balanced_state_certificate_of_bucket s c z e UQ hUQ W n k (q+1) t₀ δ σ α A hMp hCh
      ht₀ ht₀B hPay₀ hPay hE hWne hBal hWpt hα.le hBalanced (Nat.succ_ne_zero q) hk hkBudget (hTail s)
  · right
    have ht₀lt : t < t₀ := lt_of_not_ge hBal
    have hAt : 2*A*t < 1 := by
      have h := (lt_div_iff₀ (show 0 < 4*A by positivity)).mp ht₀'
      have h' := mul_lt_mul_of_pos_left ht₀lt (show 0 < 4*A by positivity)
      nlinarith only [h,h']
    obtain ⟨hG,hSmall,hEr⟩ := small_bucket_absorptions hA₀ ht ht₀lt.le ht₀B.le hα' hT₀₁ hT₀₂ hT₀₃
    let c₂ := (1-Real.exp (-(3/4)*Real.log 2))/256
    have hc₂ : 0 < c₂ := by
      unfold c₂
      have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h := Real.exp_lt_one_iff.mpr (show -(3/4:ℝ)*Real.log 2<0 by linarith)
      linarith
    have hw (j) (_ : j ∈ W) : 0 ≤ tripleWeight j := by unfold tripleWeight; positivity
    have hW : 0 < ∑ j ∈ W, tripleWeight j := by
      have hp : 0 < (∑ j ∈ W, tripleWeight j)*posPow t α := by
        have hh : 0 < σ*(1-Real.exp (-(3/4)*Real.log 2))/256 := by
          convert mul_pos hσ hc₂ using 1 <;> dsimp [c₂] <;> ring
        exact hh.trans hHeavy
      rcases mul_pos_iff.mp hp with hpos | hneg
      · exact hpos.1
      · have hpow : 0 ≤ posPow t α := by unfold posPow; positivity
        exact (not_lt_of_ge hpow hneg.2).elim
    have hBucket : c₂*σ ≤ (∑ j ∈ W, tripleWeight j)*posPow t α := by
      convert hHeavy.le using 1 <;> dsimp [c₂,t] <;> ring
    have hchild (j : W) : Nonempty (UnbalancedChildData s c z t A j.val) := by
      obtain ⟨hp,htp,hpt,_,ha,ha',hb⟩ := hWpt j j.property
      exact unbalanced_children_data s c hMp hCh (by linarith) UQ hUQ z (fun h => e h.val) δ σ
        (fun h => hE h.val h.property) j.val t A hA₀ ht hAt hp htp hpt.le ha ha' hb
    let child (j : W) := Classical.choice (hchild j)
    have hMass (j : W) : middleMass UQ (fun h : s.H => c h.val) z j.val.1 j.val.2.1 j.val.2.2 ≤ 2*A*t := by
      obtain ⟨_,_,hpt,_,_,ha',_⟩ := hWpt j j.property
      exact ha'.trans (by nlinarith [mul_le_mul_of_nonneg_left hpt.le hA₀])
    have htLower : 1/(2*(M : ℝ)) < t := by
      obtain ⟨j,hj⟩ := hWne
      obtain ⟨hp,_,hpt,_,_,_,_⟩ := hWpt j hj
      let C := fun h : s.H => c h.val
      let F := farCenters C z j.1 j.2.1 j.2.2
      have hrepr : (F.card : ℝ)/(Fintype.card s.H : ℝ) = farMass UQ C z j.1 j.2.1 j.2.2 :=
        (uniform_event_card UQ hUQ _).symm
      have hHp : (0 : ℝ) < Fintype.card s.H := by exact_mod_cast hcard₀
      have hF : (1 : ℝ) ≤ F.card := by
        have hp' : (0 : ℝ) < F.card := by
          rw [← hrepr] at hp
          linarith [(lt_div_iff₀ hHp).mp hp]
        exact_mod_cast (show 1 ≤ F.card by exact_mod_cast hp')
      have hMF : (Fintype.card s.H : ℝ) ≤ M := by
        have hh : s.H.card ≤ M := (Finset.card_le_univ s.H).trans hI
        simpa only [Fintype.card_coe] using (show (s.H.card : ℝ) ≤ M by exact_mod_cast hh)
      have hinv : (1 : ℝ)/M ≤ (1 : ℝ)/(Fintype.card s.H : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hHp hMF
      have hle := hinv.trans (div_le_div_of_nonneg_right hF hHp.le)
      rw [hrepr] at hle
      have ht' : (1:ℝ)/M < 2*t := hle.trans_lt hpt
      have hEq : (1:ℝ)/(2*(M:ℝ)) = ((1:ℝ)/M)/2 := by field_simp; ring
      rw [hEq]
      linarith
    have hTailNum : 2*((1:ℝ)/2)^k ≤ (1/8)*posPow s.H.card α*posPow t α := by
      have hmR : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
      have hmR' : (16:ℝ)/(1/2) ≤ M := by norm_num; exact_mod_cast hM
      have hL : (1 : ℝ) ≤ s.H.card := by exact_mod_cast (hSize₁)
      have hh := truncate_tail_absorb hmR (by norm_num : (0:ℝ)<1/2) hmR'
        hkBudget hCh₂ hα hα₁ hL htLower
      norm_num at hh
      exact hh.le
    exact unbalanced_certificate_from_child_data s c hMp hCh UQ hUQ z A t α δ σ c₂ k q hkBudget
      W hWsub hw hW hδ hc₂ ht hSize₁ hα.le hα₁ hAt hSmall hG hA₀ hEr hδ₂ hBucket
      child hMass hTable (hTail s) hTailNum hBad hInd

end CenterCount
#print axioms CenterCount.center_state_induction

-- Source: CenterFromTable

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

/-- Close the center-counting contradiction on the accepted coordinate
table with the prescribed finite parameters. The remaining outer argument
chooses these parameters absolutely and produces the table. -/
theorem center_contradiction_on_table
    {Row I : Type} [Fintype Row] [Fintype I] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) (c : I → Fin m → Fin B)
    (param : SplitConstants) (Cq : ℝ) (hCq : 0 ≤ Cq)
    (M k q d n : ℕ) (hM : 32 ≤ M) (hI : Fintype.card I = M)
    (hB : ∀ r i, x r i ≤ B)
    (hDim : ∀ T : Finset (Fin m × ℕ), (∀ j ∈ T, 0 < j.2 ∧ j.2 < B) →
      StrictShatters (Set.range x) T → T.card ≤ d)
    (hn : Fintype.card (Test m B) ≤ n)
    (hq : 0 < q) (hd : 0 < d) (hdn : d ≤ n) (hkn : k ≤ n)
    (hk : 3 ≤ k) (hkBudget : param.Ch*Real.log M ≤ (k : ℝ))
    (hsk : param.Cs*d ≤ (k : ℝ))
    (hqScale : (q : ℝ) ≤ Cq*Real.log (Real.exp 1*(n : ℝ)/d))
    (hcut : Real.exp 1 * (n : ℝ) / d * Real.exp (-(q : ℝ)*Real.log (3/2)/2) ≤ 1/2)
    (σ K R : ℝ) (hσ : 0 < σ)
    (hSep : ∀ i j, i ≠ j → σ/2 ≤
      (∑ a, (centerVal (c i) a-centerVal (c j) a)^2)/(m : ℝ))
    (hTable : ∀ (h : I) (S : Finset (Test m B × Bool)), S.card ≤ 2*k →
      let E := signedEvent x S
      ((8 : ℝ)^(2*k))⁻¹ ≤ weightMass (P h) E → ∃ e, IsErrorProfile x (c h) (P h) E param.δ σ e)
    (hExp : Real.exp (K*R) ≤ M)
    (hStrict : (param.Cs + param.Cs*Cq*Real.log (4/3)+3)*d*
      Real.log (Real.exp 1*(n : ℝ)/d) < param.α*K*R) :
    False := by
  classical
  have hU (s : InductionState (B := B) x P M param.Ch) :
      (varyingTests c s.H).card ≤ n := (Finset.card_le_univ _).trans hn
  have hBoth (s : InductionState (B := B) x P M param.Ch) :=
    potential_upper_and_tail x P s.H (fun h => historyEvent x (s.history h))
      (varyingTests c s.H) k q d n param.Cs Cq hB hDim hd hdn hkn (hU s) param.hCs hCq
        param.hScale hsk hqScale hcut
  obtain ⟨q₀,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  have hTail (s : InductionState (B := B) x P M param.Ch) :
      (∑ S ∈ (varyingTests c s.H).powersetCard k,
        potentialTerm x P s.H (fun h => historyEvent x (s.history h))
          (varyingTests c s.H) S k (q₀+1)) ≤ (1/2)^k := (hBoth s).2
  have hInd := center_state_induction x P c M k q₀ param.Ch param.A param.t₀ param.α param.δ σ
    hM hI.le (by linarith [param.hCh]) param.hCh₂ param.hPay param.hA param.ht₀ param.ht₀'
    param.ht₀B param.hα param.hα' param.hBalanced param.hT₀₁ param.hT₀₂ param.hT₀₃
    param.hδ.le hσ param.hδ₁ param.hδ₂ hk hkBudget hSep hTable hTail
  have hne : (Finset.univ : Finset I).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_univ,hI]
    omega)
  have hInit : IsAdmissible (B := B) x P M param.Ch Finset.univ (fun _ => []) := by
    simpa [hI] using admissible_initial (B := B) x P param.Ch (Finset.univ : Finset I) hne
  let s : InductionState (B := B) x P M param.Ch := ⟨Finset.univ,fun _ => [],hInit⟩
  have hF := hInd s
  change posPow ((Finset.univ : Finset I).card : ℝ) param.α ≤ statePotential c k (q₀+1) s at hF
  rw [Finset.card_univ, hI] at hF
  have hF' := (hBoth s).1
  change statePotential c k (q₀+1) s ≤ _ at hF'
  have hEq : (param.Cs + param.Cs*Cq*Real.log (4/3)+3)*d*
      Real.log (Real.exp 1*(n : ℝ)/d) =
      (param.Cs + param.Cs*Cq*Real.log (4/3)+3)*((d : ℝ)*Real.log (Real.exp 1*(n : ℝ)/d)) := by ring
  exact exponential_endgame param.hα.le hExp hF
    (hF'.trans_eq (congrArg Real.exp hEq.symm)) hStrict

end CenterCount
#print axioms CenterCount.center_contradiction_on_table
