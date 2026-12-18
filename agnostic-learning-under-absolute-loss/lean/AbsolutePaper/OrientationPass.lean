import AbsolutePaper.DimensionPass
import AbsolutePaper.AbsolutePAC

open scoped BigOperators
set_option maxHeartbeats 1200000
namespace AbsolutePAC.Lower

noncomputable local instance orientationPassDecEq {I : Type*} : DecidableEq I := Classical.decEq I

theorem latentOrientation_gap {J K : Type*} [Fintype J] [Fintype K] {n : ℕ}
    (x : Fin n → J × K) (j : J) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (v : (Fin n → Bool) → ℝ) (hv : ∀ s, |v s| ≤ 1) :
    signExpectation (fun _ : J => 0) (fun θ => sign (θ j) *
      signExpectation (fun i : J × K => β*sign (θ i.1)) (fun s => v (fun r => s (x r)))) ≤
        β*Real.sqrt (((sampledPoints x).filter (fun i => i.1=j)).card : ℝ) := by
  classical
  let G (θ : J → Bool) := signExpectation (fun i : J × K => β*sign (θ i.1))
    (fun s => v (fun r => s (x r)))
  let e := AbsolutePAC.flipSign j
  have hf (θ : J → Bool) : e θ j = !θ j := by simp [e,AbsolutePAC.flipSign]
  have hfo (θ : J → Bool) (i : J) (hi : i ≠ j) :
      e θ i = θ i := by simp [e,AbsolutePAC.flipSign,Function.update_of_ne hi]
  have hsign (θ : J → Bool) : sign (e θ j) = -sign (θ j) := by
    rw [hf]; cases (θ j) <;> norm_num [sign]
  have hE (θ : J → Bool) : e (e θ) = θ := e.left_inv θ
  have hMass (θ : J → Bool) : signMass (fun _ => 0) (e θ) = signMass (fun _ => 0) θ := by
    simp [signMass,biasMass]
  have hsum :
      (∑ θ, signMass (fun _ : J => 0) θ*(sign (θ j)*G (e θ))) =
        -(∑ θ, signMass (fun _ : J => 0) θ*(sign (θ j)*G θ)) := by
    rw [← e.sum_comp (fun θ => signMass (fun _ : J => 0) θ*(sign (θ j)*G (e θ)))]
    simp_rw [hMass,hsign,hE,neg_mul,mul_neg,Finset.sum_neg_distrib]
  have hand : signExpectation (fun _ : J => 0) (fun θ => sign (θ j) * G θ) =
      signExpectation (fun _ : J => 0) (fun θ => sign (θ j) * (G θ-G (e θ))/2) := by
    unfold signExpectation
    have hs (θ : J → Bool) :
        signMass (fun _ => 0) θ*(sign (θ j)*(G θ-G (e θ))/2) =
          (signMass (fun _ => 0) θ*(sign (θ j)*G θ) -
            signMass (fun _ => 0) θ*(sign (θ j)*G (e θ)))/2 := by ring
    simp_rw [hs, ← Finset.sum_div, Finset.sum_sub_distrib]
    rw [hsum]
    ring
  change signExpectation (fun _ : J => 0) (fun θ => sign (θ j)*G θ) ≤ _
  rw [hand, ← signExpectation_const (fun _ : J => 0) (β*Real.sqrt (((sampledPoints x).filter (fun i => i.1=j)).card : ℝ))]
  apply signExpectation_mono (fun _ => by norm_num)
  intro θ
  have htest := conditional_group_gap x j θ hβ hβ' v hv
  have hp (p : J → Bool) (hother : ∀ i, i ≠ j → p i = θ i)
      (i : J × K) : β * sign (p i.1) =
        if i.1 = j then β*sign (p j) else β*sign (θ i.1) := by
    split
    · rename_i h; rw [h]
    · rename_i h; rw [hother i.1 h]
  have hθ := hp θ (fun _ _ => rfl)
  have he := hp (e θ) (hfo θ)
  have hgθ : G θ = signExpectation (fun i : J × K =>
      if i.1=j then β*sign (θ j) else β*sign (θ i.1)) (fun s => v (fun r => s (x r))) := by
    unfold G
    congr 1
    funext i
    exact hθ i
  have hge : G (e θ) = signExpectation (fun i : J × K =>
      if i.1=j then β*(-sign (θ j)) else β*sign (θ i.1)) (fun s => v (fun r => s (x r))) := by
    unfold G
    simp_rw [he,hsign]
  rw [hgθ,hge]
  cases h : θ j <;> simp [h,sign] at htest ⊢ <;> linarith

#print axioms latentOrientation_gap
end AbsolutePAC.Lower
