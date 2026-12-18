import AbsolutePaper.HardPAC
import AbsolutePaper.ConditionalTest
import AbsolutePaper.WeightedSignBridge

open scoped BigOperators
set_option maxHeartbeats 1200000
namespace AbsolutePAC.Lower

noncomputable local instance hardPACConfidenceDecEq {I : Type*} : DecidableEq I := Classical.decEq I

theorem hardPAC_confidence {J K Z : Type*} [Fintype J] [Fintype K] [Fintype Z] [Nonempty J] [Nonempty K]
    {n : ℕ} (Q : Weights Z) (x : Z → Fin n → J × K)
    {R β δ : ℝ} (hR : 0 < R) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (H : Z → (Fin n → Bool) → J × K → ℝ) (hH : ∀ z s i, H z s i ∈ Set.Icc (-R) R)
    (hcorr : ∀ θ : J → Bool, 1-2*δ ≤ Q.expect (fun z =>
      signProbability (fun i : J × K => β*sign (θ i.1))
        (fun s => 1/4 ≤ signedAverage R θ (H z (fun i => s (x z i)))))) :
    1-4*δ ≤ Real.sqrt (1-(1-β^2)^n) := by
  classical
  let θp : J → Bool := fun _ => true
  let θm : J → Bool := fun _ => false
  let Tp (z : Z) (s : Fin n → Bool) := signedAverage R θp (H z s)
  let v (z : Z) (s : Fin n → Bool) : ℝ := if 0 ≤ Tp z s then 1 else -1
  have hv z s : |v z s| ≤ 1 := by dsimp [v]; split <;> norm_num
  let Pp := signWeights (fun _ : J × K => β) (fun _ => by rwa [abs_of_nonneg hβ])
  let Pm := signWeights (fun _ : J × K => -β) (fun _ => by rwa [abs_neg,abs_of_nonneg hβ])
  have hp := hcorr θp
  have hn := hcorr θm
  have hminus (z : Z) (s : Fin n → Bool) : signedAverage R θm (H z s) = - Tp z s := by
    simp [signedAverage, θp, θm, Tp, sign, Finset.sum_neg_distrib, neg_div]
  change 1-2*δ ≤ Q.expect (fun z => signProbability (fun _ : J × K => β*sign true)
      (fun s => 1/4 ≤ Tp z (fun i => s (x z i)))) at hp
  simp only [sign,if_true,mul_one] at hp
  simp only [θm,sign,Bool.false_eq_true,if_false,mul_neg,mul_one] at hn
  have Hminus (z : Z) (s : J × K → Bool) :
      (1/4:ℝ) ≤ signedAverage R (fun _ : J => false) (H z (fun i => s (x z i))) ↔
          Tp z (fun i => s (x z i)) ≤ -1/4 := by
    rw [hminus]
    constructor <;> intro h <;> linarith
  simp_rw [Hminus] at hn
  have lower (p : Z × (J × K → Bool)) :
      2*indicatorBool (1/4 ≤ Tp p.1 (fun i => p.2 (x p.1 i)))-1 ≤
      v p.1 (fun i => p.2 (x p.1 i)) := by
    dsimp [indicatorBool,v]
    split <;> split <;> linarith
  have upper (p : Z × (J × K → Bool)) :
      v p.1 (fun i => p.2 (x p.1 i)) ≤
      1-2*indicatorBool (Tp p.1 (fun i => p.2 (x p.1 i)) ≤ -1/4) := by
    dsimp [indicatorBool,v]
    split <;> split <;> linarith
  have hl := (Q.prod Pp).mono lower
  have hu := (Q.prod Pm).mono upper
  rw [(Q.prod Pp).sub,(Q.prod Pp).smul,(Q.prod Pp).const] at hl
  rw [(Q.prod Pm).sub,(Q.prod Pm).smul,(Q.prod Pm).const] at hu
  simp only [Weights.prod_expect] at hl hu
  let Fp (z : Z) := Pp.expect (fun s => v z (fun i => s (x z i)))
  let Fm (z : Z) := Pm.expect (fun s => v z (fun i => s (x z i)))
  have hh : 1-4*δ ≤ (Q.expect Fp-Q.expect Fm)/2 := by
    have hp' : 1-2*δ ≤ Q.expect (fun z => Pp.expect
      (fun s => indicatorBool (1/4 ≤ Tp z (fun i => s (x z i))))) := by
      simpa only [Pp,signWeights_probability] using hp
    have hn' : 1-2*δ ≤ Q.expect (fun z => Pm.expect
      (fun s => indicatorBool (Tp z (fun i => s (x z i)) ≤ -1/4))) := by
      simpa only [Pm,signWeights_probability] using hn
    dsimp [Fp,Fm]
    linarith
  apply hh.trans
  have e : (Q.expect Fp-Q.expect Fm)/2 = Q.expect (fun z => (Fp z-Fm z)/2) := by
    simp_rw [div_eq_inv_mul, Weights.smul, Weights.sub]
  rw [e, ← Q.const (Real.sqrt (1-(1-β^2)^n))]
  apply Q.mono
  intro z
  simpa only [Fp,Fm,Pp,Pm,signWeights_expect] using repeatedSample_testing (x z) hβ hβ' (v z) (hv z)

#print axioms hardPAC_confidence
end AbsolutePAC.Lower
