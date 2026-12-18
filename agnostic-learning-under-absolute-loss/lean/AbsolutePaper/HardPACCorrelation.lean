import AbsolutePaper.HardPAC
import AbsolutePaper.WeightedSignBridge
import AbsolutePaper.HiddenError

open scoped BigOperators
set_option maxHeartbeats 1600000
namespace AbsolutePAC.Lower

noncomputable local instance hardPACCorrelationDecEq {I : Type*} : DecidableEq I := Classical.decEq I

theorem hardPAC_correlation {J K S : Type*} [Fintype J] [Fintype K] [Fintype S]
    [Nonempty J] [Nonempty K] {n : ℕ} (P : Weights S)
    {R b w a ε δ : ℝ} (hR : 0 < R) (hb : R/2 ≤ b) (hw : 0 ≤ w) (hRw : b+w=R)
    (ha : a-w ≤ ε) (he : 0 < ε) (he' : ε ≤ R/24)
    (hobs : 4*R*n/(Fintype.card (J × K):ℝ) ≤ ε/2)
    (hvar : 16*R^2/((Fintype.card (J × K):ℝ)*ε^2) ≤ δ)
    (L : S → SampleData (J × K) n → J × K → ℝ)
    (hPAC : ∀ s : J × K → Bool, 1-δ ≤
      (P.prod (uniformWeights (Fin n → J × K))).expect
        (fun z => indicatorBool (HardGood R b w a ε (L z.1 (labelSample s z.2)) s)))
    (θ : J → Bool) :
    1-2*δ ≤ (P.prod (uniformWeights (Fin n → J × K))).expect (fun z =>
      signProbability (fun i : J × K => (12*ε/R)*sign (θ i.1))
        (fun s => 1/4 ≤ signedAverage R θ
          (fun i => clip R (L z.1 (labelSample s z.2) i)))) := by
  classical
  let β := 12*ε/R
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hβ' : β ≤ 1/2 := (div_le_iff₀ hR).2 (by linarith)
  let bp (i : J × K) := β*sign (θ i.1)
  have hbp (i : J × K) : |bp i| ≤ 1 := by
    dsimp [bp]
    rw [abs_mul,abs_sign,abs_of_nonneg hβ,mul_one]
    linarith
  let Q := P.prod (uniformWeights (Fin n → J × K))
  let B := signWeights bp hbp
  let H (z : S × (Fin n → J × K)) (s : J × K → Bool) (i : J × K) :=
    clip R (L z.1 (labelSample s z.2) i)
  let C (z) (s) := 1/4 ≤ signedAverage R θ (H z s)
  let A (z : S × (Fin n → J × K)) (s : J × K → Bool) := HardGood R b w a ε (L z.1 (labelSample s z.2)) s
  let E (z : S × (Fin n → J × K)) (s : J × K → Bool) := ε ≤ |(∑ i : J × K,
       (b*sign (θ i.1)-H z s i)*(sign (s i)-bp i))/(Fintype.card (J × K):ℝ)|
  have HA : 1-δ ≤ (Q.prod B).expect (fun p => indicatorBool (A p.1 p.2)) := by
    rw [Weights.prod_expect, Q.compose_comm B, ← B.const (1-δ)]
    exact B.mono hPAC
  have HE : (Q.prod B).expect (fun p => indicatorBool (E p.1 p.2)) ≤ δ := by
    rw [Weights.prod_expect, ← Q.const δ]
    apply Q.mono
    intro z
    let cx (t : {i // i ∈ sampledPoints z.2} → Bool) (i : J × K) :=
      b*sign (θ i.1)-clip R (L z.1 (fun j => (z.2 j,observedSign z.2 t j)) i)
    have hc t i : |cx t i| ≤ 2*R := by
      have hbc : 0 ≤ b := by linarith
      have hbc' : b ≤ R := by linarith
      have hu := clip_bounded hR.le (L z.1 (fun j => (z.2 j,observedSign z.2 t j)) i)
      have HH := abs_sub (b*sign (θ i.1)) (clip R (L z.1 (fun j => (z.2 j,observedSign z.2 t j)) i))
      rw [abs_mul,abs_of_nonneg hbc,abs_sign,mul_one] at HH
      have HL : |clip R (L z.1 (fun j => (z.2 j,observedSign z.2 t j)) i)| ≤ R :=
        abs_le.mpr hu
      exact HH.trans (by linarith)
    have HH := hiddenError z.2 hbp hR he hobs hvar cx hc
    convert HH using 1
    unfold Weights.expect B signWeights signProbability signExpectation indicatorBool E
    refine Finset.sum_congr (by ext; simp) ?_
    intro s _
    rfl
  have implication (p : (S × (Fin n → J × K)) × (J × K → Bool))
      (hA : A p.1 p.2) (hE : ¬ E p.1 p.2) : C p.1 p.2 := by
    have hh (i) := clip_bounded hR.le (L p.1.1 (labelSample p.2 p.1.2) i)
    have hg := (hardGood_clip hR.le hA) θ p.2
    have hreg := uniformAbsRisk_comparator (show 0 ≤ b by linarith) hw hRw θ p.2 (H p.1 p.2) hh
    have hm := mean_replacement (b:=b) (β:=β) hR θ (H p.1 p.2)
    have hm' : (∑ i : J × K, (b*sign (θ i.1)-H p.1 p.2 i)*(sign (p.2 i)-bp i))/(Fintype.card (J × K):ℝ) =
        (∑ i : J × K, (b*sign (θ i.1)-H p.1 p.2 i)*sign (p.2 i))/(Fintype.card (J × K):ℝ) -
          β*(b-R*signedAverage R θ (H p.1 p.2)) := by
      rw [← hm, ← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      unfold bp
      ring
    have hE' : -ε ≤ (∑ i : J × K,
        (b*sign (θ i.1)-H p.1 p.2 i)*(sign (p.2 i)-bp i))/(Fintype.card (J × K):ℝ) := by
      apply (abs_le.mp (le_of_lt (lt_of_not_ge hE))).1
    rw [hm'] at hE'
    apply correlation_forced hR he hb ha rfl
    change uniformAbsRisk R p.2 (H p.1 p.2) ≤ uniformAbsRisk R p.2 (hardValue b w θ p.2)+a+ε at hg
    linarith
  have hh := (Q.prod B).rotated_indicator_compare (fun p => A p.1 p.2) (fun p => E p.1 p.2)
      (fun p => C p.1 p.2) implication
  have HH : 1-2*δ ≤ (Q.prod B).expect (fun p => indicatorBool (C p.1 p.2)) := by linarith
  rw [Weights.prod_expect] at HH
  have e (z : S × (Fin n → J × K)) :
      B.expect (fun j => indicatorBool (C (z,j).1 (z,j).2)) =
        signProbability bp (fun s => C z s) := signWeights_probability bp hbp _
  simp_rw [e] at HH
  exact HH

#print axioms hardPAC_correlation
end AbsolutePAC.Lower
