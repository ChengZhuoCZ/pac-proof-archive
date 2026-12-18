import AbsolutePaper.ReverseAdapted
import AbsolutePaper.BankRiskAggregation
import AbsolutePaper.ActualForwardConditional
import AbsolutePaper.ActualReverseConditional
import AbsolutePaper.TwoFiltration
import AbsolutePaper.PopulationRates

namespace AbsolutePAC.Risk
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
attribute [local irreducible] bankPrediction bankAverage populationRisk prefixSeedPrediction
variable {F X : Type*} [Nonempty F] [MeasurableSpace X] {n : ℕ}
  [MeasurableSpace (Fin (n+1))] [MeasurableSingletonClass (Fin (n+1))]
  [MeasurableSpace (Equiv.Perm (Fin (n+1)))]
  [MeasurableSingletonClass (Equiv.Perm (Fin (n+1)))]
  [∀ t : Fin (n+1), MeasurableSpace (Seed (t.val+1))]
  [∀ t : Fin (n+1), MeasurableSingletonClass (Seed (t.val+1))]
  [∀ t : Fin (n+1), Nonempty (Seed (t.val+1))]

set_option maxHeartbeats 400000 in
/-- This is the manuscript's exponential bound on the concrete coupled learning rule;
both the forward and reverse comparisons are unconditional theorems about that rule. -/
theorem bank_population_mgf (P : Measure (X×ℝ)) [IsProbabilityMeasure P]
    (f : F→X→ℝ) (hm : ∀ m, Measurable (empiricalData (m:=m) f)) (R : ℝ≥0) (hR : 0 < R)
    (hf : ∀ θ x, f θ x ∈ Set.Icc (-(R:ℝ)) R) (hY : ∀ᵐ z ∂P, z.2 ∈ Set.Icc (-(R:ℝ)) R)
    {a : ℝ} (ha : 0 < a) (d : ℕ)
    (hfat : ∀ xs : Fin (d+1) → X, ¬ Threshold.ListFatShatters f xs a)
    (g : F) (hg : Measurable (f g)) {u : ℝ} (hu : 0 ≤ u) :
    mgf (fun w : BankSample (n+1) X => ((n+1:ℕ):ℝ)*
      (populationRisk P (bankAverage f R w)-populationRisk P (f g))-
        ∑ k ∈ Finset.range (n+1),paperBudget R a d k) (bankSampleLaw (n:=n) P) u ≤
      Real.exp (8*((n+1:ℕ):ℝ)*(R:ℝ)^2*u^2) := by
  classical
  let N := n+1
  let μ := bankSampleLaw (n:=n) P
  let Δ (j : Fin (n+1)) (w : BankSample (n+1) X) := bankLossDifference f R g w.1.1 w.1.2 w.2 j
  let L (j : Fin (n+1)) (w : BankSample (n+1) X) :=
    populationRisk P (bankPrediction f R w.1.1 w.1.2 w.2 j)
  let Lg := populationRisk P (f g)
  let U (k : ℕ) (w : BankSample (n+1) X) := if h : k < N then -Δ ⟨k,h⟩ w else 0
  let V (k : ℕ) (w : BankSample (n+1) X) :=
    if h : k < N then Δ ⟨n-k,lt_of_le_of_lt (Nat.sub_le n k) (Nat.lt_succ_self _)⟩ w else 0
  let Fwd (k : ℕ) (w : BankSample (n+1) X) := if h : k < N then L ⟨k,h⟩ w - Lg else 0
  let b := paperBudget R a d
  let E (w : BankSample (n+1) X) := (N:ℝ)*(populationRisk P (bankAverage f R w)-Lg)-
    ∑ k ∈ Finset.range N,b k
  have hA (k : ℕ) := bankForwardInfo_le (n:=n) P k
  have hG (k : ℕ) := reverseInfo_le (N:=n+1) (X:=X) k
  have hUa (k : ℕ) : Measurable[bankForwardInfo (n:=n) (X:=X) (k+1)] (U k) := by
    by_cases hk : k < N
    · simpa [U,hk] using (adapted_bank_forward f hm R g hg ⟨k,hk⟩).neg
    · simp [U,hk,measurable_const]
  have hVa (k : ℕ) : Measurable[reverseInfo (N:=n+1) (X:=X) (k+1)] (V k) := by
    by_cases hk : k < N
    · have hidx : n+1-(n-k) = k+1 := by dsimp [N] at hk; omega
      simpa [V,hk,hidx] using adapted_bank_reverse f hm g hg
        (⟨n-k,lt_of_le_of_lt (Nat.sub_le n k) (Nat.lt_succ_self _)⟩ : Fin (n+1))
    · simp [V,hk,measurable_const]
  have hΔ (j : Fin (n+1)) (w : BankSample (n+1) X) :
      Δ j w ∈ Set.Icc (-(2*(R:ℝ))) (2*(R:ℝ)) :=
    absolute_loss_difference_bound (bank_prediction_range f hf w j _) (hf g _)
  have hUb (k : ℕ) (w : BankSample (n+1) X) : -(2*(R:ℝ)) ≤ U k w ∧ U k w ≤ 2*(R:ℝ) := by
    by_cases hk : k < N
    · simp only [U,hk,dif_pos]
      have hd := hΔ ⟨k,hk⟩ w
      constructor <;> linarith [hd.1,hd.2]
    · simp [U,hk,R.coe_nonneg]
  have hVb (k : ℕ) (w : BankSample (n+1) X) : -(2*(R:ℝ)) ≤ V k w ∧ V k w ≤ 2*(R:ℝ) := by
    by_cases hk : k < N
    · simpa [V,hk] using hΔ ⟨n-k,lt_of_le_of_lt (Nat.sub_le n k) (Nat.lt_succ_self _)⟩ w
    · simp [V,hk,R.coe_nonneg]
  let mΩ : MeasurableSpace (BankSample (n+1) X) := inferInstance
  have hint {M : MeasurableSpace (BankSample (n+1) X)} (hle : M ≤ mΩ)
      {S : BankSample (n+1) X→ℝ} (hS : Measurable[M] S)
      (hS' : ∀ w,-(2*(R:ℝ)) ≤ S w ∧ S w ≤ 2*(R:ℝ)) : Integrable S μ := by
    exact (integrable_const (2*(R:ℝ))).mono' ((hS.mono hle le_rfl).aestronglyMeasurable)
      (ae_of_all _ fun w => abs_le.mpr (hS' w))
  have hFw (k : ℕ) : μ[U k|bankForwardInfo (n:=n) (X:=X) k] =ᵐ[μ] -(Fwd k) := by
    by_cases hk : k < N
    · have hh := actual_forward_conditional P f hm hf hY g hg ⟨k,hk⟩
      have hneg := (condExp_neg (μ:=μ) (Δ ⟨k,hk⟩)
        (bankForwardInfo (n:=n) (X:=X) k)).trans (hh.neg)
      simpa [U,Fwd,hk,L,Lg,Δ,Pi.neg_def] using hneg
    · have zU : U k = 0 := by funext w; simp [U,hk,Pi.zero_apply]
      have zF : Fwd k = 0 := by funext w; simp [Fwd,hk,Pi.zero_apply]
      rw [zU,zF,condExp_zero,neg_zero]
  have hRv (k : ℕ) : ∀ᵐ w ∂μ, (μ[V k|reverseInfo (N:=n+1) (X:=X) k]) w ≤ b (N-1-k) := by
    by_cases hk : k < N
    · have hix : n-(n-k) = k := by dsimp [N] at hk; omega
      simpa [V,hk,Δ,N,b,paperBudget_eq,hix] using
        actual_reverse_conditional P f hm ha hf d hfat g hg
          (⟨n-k,lt_of_le_of_lt (Nat.sub_le n k) (Nat.lt_succ_self _)⟩ : Fin (n+1))
    · have hb : 0 ≤ b (N-1-k) := by
        unfold b paperBudget localRiskBudget Partial.chainConstant
        positivity
      have zV : V k = 0 := by funext w; simp [V,hk,Pi.zero_apply]
      rw [zV,condExp_zero]
      exact ae_of_all _ (fun _ => hb)
  have hOpp (k : ℕ) (hk : k<N) (w : BankSample (n+1) X) : V k w = -U (N-1-k) w := by
    have hh : N-1-k<N := by dsimp [N]; omega
    simp only [V,U,hk,hh,dif_pos,neg_neg]
    exact congrArg (fun j => Δ j w) (Fin.ext (by simp [N]))
  have hEcomp (w : BankSample (n+1) X) :
      E w ≤ ∑ k ∈ Finset.range N,(Fwd k w-b k) := by
    have hJ' : (N:ℝ)*populationRisk P (bankAverage f R w) ≤ ∑ j : Fin (n+1),L j w :=
      bank_average_risk_le P (Nat.succ_pos n) f hm hf hY w
    rw [Finset.sum_sub_distrib]
    have hsum : (∑ k ∈ Finset.range N,Fwd k w) =
        (∑ j : Fin (n+1), L j w) - (N:ℝ)*Lg := by
      have hs : ∀ j : Fin N, Fwd j.val w = L j w-Lg := fun j => by simp [Fwd,j.isLt]
      calc
        _ = ∑ j : Fin N,Fwd j.val w := Finset.sum_range _
        _ = ∑ j : Fin N,(L j w-Lg) := Finset.sum_congr rfl (fun j _ => hs j)
        _ = _ := by
          rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [hsum]
    unfold E
    linarith
  have hER (w : BankSample (n+1) X) : populationRisk P (bankAverage f R w) ∈ Set.Icc 0 (2*(R:ℝ)) :=
    populationRisk_range P ((measurable_bankAverage P f hm R).comp (measurable_const.prodMk measurable_id))
      (bank_average_range f hf w) hY
  have hLg := populationRisk_range P hg (hf g) hY
  have hEm : Measurable E :=
    (((measurable_populationRisk P _ (measurable_bankAverage P f hm R)).sub_const Lg).const_mul N).sub_const _
  have hEint (t : ℝ) : Integrable (fun w => Real.exp (t*E w)) μ := by
    refine exp_mul_integrable_of_abs_bound hEm.aemeasurable
      (B := (N:ℝ)*(2*(R:ℝ)) + |∑ k ∈ Finset.range N,b k|) ?_ t
    apply ae_of_all
    intro w
    have hlim : |populationRisk P (bankAverage f R w)-Lg| ≤ 2*(R:ℝ) := by
      rw [abs_le]
      constructor <;> linarith [(hER w).1,(hER w).2,hLg.1,hLg.2]
    unfold E
    calc
      _ ≤ |(N:ℝ)*(populationRisk P (bankAverage f R w)-Lg)| + |∑ k ∈ Finset.range N,b k| := by
        simpa only [sub_eq_add_neg,abs_neg] using
          abs_add_le ((N:ℝ)*(populationRisk P (bankAverage f R w)-Lg)) (-(∑ k ∈ Finset.range N,b k))
      _ ≤ _ := by
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg N)]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hlim (Nat.cast_nonneg N)) _
  exact two_filtration_mgf N R hR U V _ _ hA hG bankForwardInfo_mono reverseInfo_mono
    hUa hVa (fun k => hint (hA _) (hUa k) (hUb k)) (fun k => hint (hG _) (hVa k) (hVb k))
    (fun k => ae_of_all _ (hUb k)) (fun k => ae_of_all _ (hVb k))
    Fwd (fun k _ => b k) hFw hRv hOpp E hEint (ae_of_all _ hEcomp) hu

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.bank_population_mgf
