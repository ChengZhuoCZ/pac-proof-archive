import AbsolutePaper.HardPAC
import AbsolutePaper.WeightedSignBridge
import AbsolutePaper.OrientationPass

open scoped BigOperators
set_option maxHeartbeats 1200000
namespace AbsolutePAC.Lower

noncomputable local instance hardPACRatesDecEq {I : Type*} : DecidableEq I := Classical.decEq I

noncomputable def groupAverage {J K : Type*} [Fintype K] (R : ℝ)
    (h : J × K → ℝ) (j : J) : ℝ := (∑ k, h (j,k))/((Fintype.card K:ℝ)*R)

theorem abs_groupAverage {J K : Type*} [Fintype K] [Nonempty K] {R : ℝ} (hR : 0 < R)
    (h : J × K → ℝ) (hh : ∀ i, h i ∈ Set.Icc (-R) R) (j : J) :
    |groupAverage R h j| ≤ 1 := by
  unfold groupAverage
  have hK : 0 < (Fintype.card K : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hKR : 0 < (Fintype.card K : ℝ)*R := mul_pos hK hR
  rw [abs_div,abs_of_pos hKR]
  apply (div_le_one hKR).2
  calc
    _ ≤ ∑ k, |h (j,k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : K, R := Finset.sum_le_sum (fun k _ => abs_le.mpr (hh (j,k)))
    _ = _ := by simp

theorem signedAverage_eq_groups {J K : Type*} [Fintype J] [Fintype K] [Nonempty J] [Nonempty K]
    {R : ℝ} (hR : 0 < R) (θ : J → Bool) (h : J × K → ℝ) :
    signedAverage R θ h = (∑ j, sign (θ j)*groupAverage R h j)/(Fintype.card J:ℝ) := by
  unfold signedAverage groupAverage
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]
  have hJ : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card J ≠ 0)
  have hK : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card K ≠ 0)
  rw [Fintype.card_prod]
  push_cast
  rw [div_div]
  congr 1
  ring

theorem abs_signedAverage {J K : Type*} [Fintype J] [Fintype K] [Nonempty J] [Nonempty K]
    {R : ℝ} (hR : 0 < R) (θ : J → Bool) (h : J × K → ℝ) (hh : ∀ i, h i ∈ Set.Icc (-R) R) :
    |signedAverage R θ h| ≤ 1 := by
  rw [signedAverage_eq_groups hR, abs_div]
  have hJ : 0 < (Fintype.card J : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  rw [abs_of_pos hJ]
  apply (div_le_one hJ).2
  calc
    _ ≤ ∑ j, |sign (θ j)*groupAverage R h j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : J, (1:ℝ) := Finset.sum_le_sum (fun j _ => by
      rw [abs_mul,abs_sign,one_mul]; exact abs_groupAverage hR h hh j)
    _ = _ := by simp

theorem hardPAC_dimension {J K Z : Type*} [Fintype J] [Fintype K] [Fintype Z] [Nonempty J] [Nonempty K]
    {n : ℕ} (Q : Weights Z) (x : Z → Fin n → J × K)
    {R β δ : ℝ} (hR : 0 < R) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hδ : δ ≤ 1/16)
    (H : Z → (Fin n → Bool) → J × K → ℝ) (hH : ∀ z s i, H z s i ∈ Set.Icc (-R) R)
    (hcorr : ∀ θ : J → Bool, 1-2*δ ≤ Q.expect (fun z =>
      signProbability (fun i : J × K => β*sign (θ i.1))
        (fun s => 1/4 ≤ signedAverage R θ (H z (fun i => s (x z i)))))) :
    (3/32:ℝ) ≤ β * Real.sqrt ((n:ℝ)/(Fintype.card J:ℝ)) := by
  classical
  let O := signWeights (fun _ : J => 0) (fun _ => by norm_num)
  let P (θ : J → Bool) := signWeights (fun i : J × K => β*sign (θ i.1)) (by
    intro i
    rwa [abs_mul,abs_sign,mul_one,abs_of_nonneg hβ])
  let T (θ : J → Bool) (z : Z) (s : J × K → Bool) := signedAverage R θ (H z (fun i => s (x z i)))
  have successLower (θ : J → Bool) : (3/32:ℝ) ≤
      (Q.prod (P θ)).expect (fun p => T θ p.1 p.2) := by
    have pointwise (p : Z × ((J × K) → Bool)) :
        5/4 * indicatorBool (1/4 ≤ T θ p.1 p.2)-1 ≤ T θ p.1 p.2 := by
      have hh : -1 ≤ T θ p.1 p.2 := (abs_le.mp (abs_signedAverage hR θ (H p.1 (fun i => p.2 (x p.1 i))) (hH p.1 (fun i => p.2 (x p.1 i))))).1
      unfold indicatorBool
      split <;> linarith
    have hh := (Q.prod (P θ)).mono pointwise
    rw [Weights.sub, Weights.smul, Weights.const] at hh
    have hp : 1-2*δ ≤ Q.expect (fun z => (P θ).expect (fun s => indicatorBool (1/4 ≤ T θ z s))) := by
      simpa only [P,T,signWeights_probability] using hcorr θ
    have heq : (Q.prod (P θ)).expect (fun p => indicatorBool (1/4 ≤ T θ p.1 p.2)) =
        Q.expect (fun z => (P θ).expect (fun s => indicatorBool (1/4 ≤ T θ z s))) := Weights.prod_expect _ _ _
    rw [heq] at hh
    linarith
  have lower : (3/32:ℝ) ≤ O.expect (fun θ => (Q.prod (P θ)).expect (fun p => T θ p.1 p.2)) := by
    rw [← O.const (3/32:ℝ)]
    exact O.mono successLower
  have upper (z : Z) : O.expect (fun θ => (P θ).expect (fun s => T θ z s)) ≤
      β * Real.sqrt ((n:ℝ)/(Fintype.card J:ℝ)) := by
    let v (j : J) (s : Fin n → Bool) := groupAverage R (H z s) j
    let N : ℝ := Fintype.card J
    have hN : 0 < N := by dsimp [N]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
    have heq (θ : J → Bool) (s : J × K → Bool) :
        T θ z s = N⁻¹ * ∑ j : J, sign (θ j)*v j (fun i => s (x z i)) := by
      unfold T v
      rw [signedAverage_eq_groups hR, div_eq_mul_inv]; ring
    simp_rw [heq,Weights.smul,Weights.expect_finset_sum]
    have hx : ∀ θ j, (P θ).expect (fun s => sign (θ j)*v j (fun i => s (x z i))) =
        sign (θ j)*(P θ).expect (fun s => v j (fun i => s (x z i))) := fun _ _ => Weights.smul _ _ _
    simp_rw [hx]
    have Hterm (j : J) :
        O.expect (fun θ => sign (θ j)*(P θ).expect (fun s => v j (fun i => s (x z i)))) ≤
          β * Real.sqrt (((sampledPoints (x z)).filter (fun i => i.1=j)).card : ℝ) := by
      simpa only [O,P,signWeights_expect] using latentOrientation_gap (x z) j hβ hβ' (v j) (fun s => abs_groupAverage hR _ (hH z s) j)
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset J)) (fun j _ => Hterm j)
    calc
      _ ≤ N⁻¹ * ∑ j : J, β*Real.sqrt (((sampledPoints (x z)).filter (fun i => i.1=j)).card : ℝ) :=
        mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hN.le)
      _ = β * ((∑ j : J, Real.sqrt (((sampledPoints (x z)).filter (fun i => i.1=j)).card : ℝ))/N) := by
        rw [← Finset.mul_sum,div_eq_mul_inv]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (finite_cauchy_counts _ (group_distinct_total (x z)) Fintype.card_pos) hβ
  apply lower.trans
  simp_rw [Weights.prod_expect]
  rw [O.compose_comm Q, ← Q.const (β*Real.sqrt ((n:ℝ)/(Fintype.card J:ℝ)))]
  exact Q.mono upper

#print axioms hardPAC_dimension
end AbsolutePAC.Lower
