import GapEnergyProof

-- Source module VarianceIdentity

open scoped BigOperators
namespace CriticalEntropy

variable {R A : Type*} [Fintype R] [Fintype A]

noncomputable def meanVariance (P : FiniteLaw R) (x : R → A → ℤ) : ℝ :=
  P.E (fun r => (nL2 (fun i => (x r i:ℝ)-coordinateMean P x i))^2)

noncomputable def meanAround (P : FiniteLaw R) (x : R → A → ℤ) (u : A → ℝ) : ℝ :=
  P.E (fun r => (nL2 (fun i => (x r i:ℝ)-u i))^2)

theorem meanAround_variance (P : FiniteLaw R) (x : R → A → ℤ) (u : A → ℝ) :
    meanAround P x u = meanVariance P x+(nL2 (fun i => coordinateMean P x i-u i))^2 := by
  unfold meanAround meanVariance
  simp_rw [nL2_sq,div_eq_mul_inv,mul_comm _ ((Fintype.card A:ℝ)⁻¹),P.E_smul,P.E_sum]
  have h (i : A) : P.E (fun r => ((x r i:ℝ)-u i)^2) =
      P.E (fun r => ((x r i:ℝ)-coordinateMean P x i)^2)+(coordinateMean P x i-u i)^2 := by
    unfold coordinateMean
    have hh := P.E_sq_center (fun r => (x r i:ℝ)) (u i)
    have he : (fun r => ((x r i:ℝ)-u i)^2) = (fun r => (u i-(x r i:ℝ))^2) :=
      funext fun r => by ring
    rw [he,hh]
    ring
  simp_rw [h,Finset.sum_add_distrib,mul_add]

theorem gapEnergy_eq_variance (P : FiniteLaw R) (x : R → A → ℤ) (k : A → ℤ)
    (hm : 0 < Fintype.card A) :
    gapEnergy P x k = meanVariance P x-1/4 +
      (nL2 (fun i => coordinateMean P x i-((k i:ℝ)+1/2)))^2 := by
  let c (i : A) : ℝ := (k i:ℝ)+1/2
  have hc : (Fintype.card A:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have heq : gapEnergy P x k = meanAround P x c - 1/4 := by
    unfold gapEnergy meanAround
    simp only [c]
    simp_rw [gap_eq_sq,nL2_sq,div_eq_mul_inv,mul_comm _ ((Fintype.card A:ℝ)⁻¹),
      P.E_smul,P.E_sum,P.E_sub,P.E_const,Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change ((Fintype.card A:ℝ))⁻¹ * _ = _
    field_simp
    <;> ring
  rw [heq,meanAround_variance]
  simp only [c]
  ring

#print axioms meanAround_variance
#print axioms gapEnergy_eq_variance
end CriticalEntropy

-- Source module VarianceGapMaster

namespace CriticalEntropy

variable {R A : Type*} [Fintype R] [Fintype A]

theorem norm_square_add_bound {A : Type*} [Fintype A] (a b : A → ℝ) :
    (nL2 (fun i => a i+b i))^2 ≤ 2*(nL2 a)^2+2*(nL2 b)^2 := by
  have ht := nL2_triangle a b
  have ha := nL2_nonneg a
  have hb := nL2_nonneg b
  have hc := nL2_nonneg (fun i => a i+b i)
  have hsq := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ nL2 a+nL2 b+nL2 (fun i => a i+b i) by linarith)
  nlinarith only [hsq,sq_nonneg (nL2 a-nL2 b)]

theorem variance_gap_master_of_bound (P : FiniteLaw R) (x : R → A → ℤ)
    (k : A → ℤ) (u : A → ℝ) (hm : 0 < Fintype.card A)
    (r C ξ : ℝ) (hξ : 0 ≤ ξ)
    (hV : 1/4 ≤ meanVariance P x)
    (hDrift : (nL2 (fun i => coordinateMean P x i-u i))^2 ≤ r)
    (hGapBound : gapEnergy P x k ≤ (1/8)*(nL2 (fun i => u i-((k i:ℝ)+1/2)))^2+C*r+ξ) :
    (nL2 (fun i => u i-((k i:ℝ)+1/2)))^2 ≤ 2*r+2*gapEnergy P x k ∧
    gapEnergy P x k ≤ ((4/3)*(C+1/4))*r+2*ξ := by
  let c (i : A) : ℝ := (k i:ℝ)+1/2
  let m := coordinateMean P x
  have he := gapEnergy_eq_variance P x k hm
  have hD : (nL2 (fun i => m i-c i))^2 ≤ gapEnergy P x k := by
    change gapEnergy P x k = meanVariance P x-1/4+(nL2 (fun i => m i-c i))^2 at he
    linarith
  have hSwap : nL2 (fun i => u i-m i) = nL2 (fun i => m i-u i) := by
    unfold nL2
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hh := norm_square_add_bound (fun i => u i-m i) (fun i => m i-c i)
  rw [hSwap] at hh
  simp only [sub_add_sub_cancel] at hh
  have hNorm : (nL2 (fun i => u i-c i))^2 ≤ 2*r+2*gapEnergy P x k :=
     hh.trans (add_le_add (mul_le_mul_of_nonneg_left hDrift (by norm_num))
       (mul_le_mul_of_nonneg_left hD (by norm_num)))
  refine ⟨hNorm,?_⟩
  change gapEnergy P x k ≤ (1/8)*(nL2 (fun i => u i-c i))^2+C*r+ξ at hGapBound
  nlinarith only [hGapBound,hNorm,hξ]

#print axioms variance_gap_master_of_bound
end CriticalEntropy

-- Source module VarianceSupport

open scoped BigOperators
namespace CriticalEntropy

variable {R A : Type*} [Fintype R] [Fintype A]

def Dominated (Q P : FiniteLaw R) (M : ℝ) : Prop :=
  ∀ r, Q.w r ≤ M*P.w r

theorem Dominated.trans {P Q H : FiniteLaw R} {M N : ℝ} (hM : 0 ≤ M)
    (h : Dominated H Q M) (h' : Dominated Q P N) : Dominated H P (M*N) := by
  intro r
  exact (h r).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (h' r) hM)

theorem Dominated.prior_support {P Q : FiniteLaw R} {M : ℝ} (h : Dominated Q P M)
    (r : R) (hr : 0 < Q.w r) : 0 < P.w r := by
  by_contra! hn
  have hz : P.w r=0 := le_antisymm hn (P.w_nonneg r)
  have hh := h r
  rw [hz,mul_zero] at hh
  exact (not_le_of_gt hr) hh

theorem dom_self (P : FiniteLaw R) {M : ℝ} (hM : 1 ≤ M) : Dominated P P M := by
  intro r
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hM (P.w_nonneg r)

theorem meanAround_le_of_support (P : FiniteLaw R) (x : R → A → ℤ) (u : A → ℝ) (M : ℝ)
    (h : ∀ r, 0 < P.w r → (nL2 (fun i => (x r i:ℝ)-u i))^2 ≤ M) :
    meanAround P x u ≤ M := by
  unfold meanAround
  rw [← P.E_const M]
  exact P.E_mono_on_support h

theorem drift_le_of_variance_lower (P : FiniteLaw R) (x : R → A → ℤ) (u : A → ℝ)
    (M ε : ℝ) (hV : ε ≤ meanVariance P x)
    (h : ∀ r, 0 < P.w r → (nL2 (fun i => (x r i:ℝ)-u i))^2 ≤ M) :
    (nL2 (fun i => coordinateMean P x i-u i))^2 ≤ M-ε := by
  have hu := meanAround_le_of_support P x u M h
  rw [meanAround_variance] at hu
  linarith

theorem restricted_variance_drift (P Q : FiniteLaw R) (x : R → A → ℤ) (u : A → ℝ)
    (M ε D : ℝ) (hdom : Dominated Q P D)
    (hV : ε ≤ meanVariance Q x)
    (h : ∀ r, 0 < P.w r → (nL2 (fun i => (x r i:ℝ)-u i))^2 ≤ M) :
    (nL2 (fun i => coordinateMean Q x i-u i))^2 ≤ M-ε :=
  drift_le_of_variance_lower Q x u M ε hV (fun r hr => h r (hdom.prior_support r hr))

#print axioms restricted_variance_drift
end CriticalEntropy

-- Source module VarianceReduction

open scoped BigOperators
namespace CriticalEntropy

variable {R A : Type*} [Fintype R] [Fintype A]

theorem variance_reduction_of_local_gap (P₀ : FiniteLaw R) (x : R → A → ℤ)
    (k : A → ℤ) (u : A → ℝ) (hm : 0 < Fintype.card A)
    {C ξ D η M : ℝ} (hξ : 0 ≤ ξ) (hD : 0 ≤ D) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hM : 1 ≤ M)
    (hSup : ∀ r, 0 < P₀.w r → (nL2 (fun i => (x r i:ℝ)-u i))^2 ≤ 1/4+(1+η)*D)
    (hLocal :
      (∀ Q : FiniteLaw R, Dominated Q P₀ M →
          (nL2 (fun i => coordinateMean Q x i-u i))^2 ≤ 2*η*D) →
        gapEnergy P₀ x k ≤ (1/8)*(nL2 (fun i => u i-((k i:ℝ)+1/2)))^2 + C*(2*η*D)+ξ)
    (hsmall : ((4/3)*(C+1/4))*(2*η*D)+2*ξ ≤ (1-η)*D) :
    ∃ Q : FiniteLaw R, Dominated Q P₀ M ∧ meanVariance Q x ≤ 1/4+(1-η)*D := by
  by_contra! h
  have hDrift (Q : FiniteLaw R) (hDom : Dominated Q P₀ M) :
      (nL2 (fun i => coordinateMean Q x i-u i))^2 ≤ 2*η*D := by
    have hh := restricted_variance_drift P₀ Q x u (1/4+(1+η)*D)
      (1/4+(1-η)*D) M hDom (h Q hDom).le hSup
    nlinarith only [hh]
  have hV := h P₀ (dom_self P₀ hM)
  have hV' : (1:ℝ)/4 ≤ meanVariance P₀ x := by
    nlinarith only [hV,mul_nonneg (sub_nonneg.mpr hη1) hD]
  have hmaster := (variance_gap_master_of_bound P₀ x k u hm
      (2*η*D) C ξ hξ hV' (hDrift P₀ (dom_self P₀ hM)) (hLocal hDrift)).2
  have hGap := gapEnergy_eq_variance P₀ x k hm
  have hnn := sq_nonneg (nL2 (fun i => coordinateMean P₀ x i-((k i:ℝ)+1/2)))
  linarith only [hV,hGap,hnn,hmaster.trans hsmall]

#print axioms variance_reduction_of_local_gap
end CriticalEntropy

-- Source module VarianceTrim

open scoped BigOperators
namespace CriticalEntropy

variable {R A : Type*} [Fintype R] [Fintype A]

theorem variance_trim_event (P : FiniteLaw R) (x : R → A → ℤ)
    {B η τ D : ℝ} (hB : 2 ≤ B) (hη : 0 < η) (hη1 : η ≤ 1)
    (hτ : 0 < τ) (hD : τ ≤ D) (hDB : D ≤ B^2)
    (hV : meanVariance P x = 1/4+D) :
    let r := 1/4+(1+η)*D
    let F := Finset.univ.filter (fun y =>
      (nL2 (fun i => (x y i:ℝ)-coordinateMean P x i))^2 ≤ r)
    η*τ/(3*B^2) ≤ P.mass F := by
  classical
  intro r F
  let f y := (nL2 (fun i => (x y i:ℝ)-coordinateMean P x i))^2
  have hDp : 0 < D := hτ.trans_le hD
  have hr : 0 < r := by dsimp [r]; positivity
  have hB2 : 0 < 3*B^2 := by positivity
  have hV' : P.E f = 1/4+D := hV
  have hmass := P.high_mass_of_mean_bound f (fun _ => sq_nonneg _) hr hV'.le
  have he : 1-(1/4+D)/r = η*D/r := by
    dsimp [r]
    field_simp
    <;> ring
  rw [he] at hmass
  have hR : r ≤ 3*B^2 := by
    have hηD := mul_le_mul_of_nonneg_right hη1 hDp.le
    dsimp [r]
    nlinarith only [hηD,hDB,hB,sq_nonneg (B-2)]
  refine le_trans ?_ hmass
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD hη.le) hB2.le).trans
    (div_le_div_of_nonneg_left (by positivity) hr hR)

#print axioms variance_trim_event
end CriticalEntropy

-- Source module StabilityParameters

namespace CriticalEntropy

theorem log_base_budget {B τ : ℝ} (hB : 2 ≤ B) (hτ : 0 < τ) (hτ1 : τ < 1) :
    1 ≤ Real.log (Real.exp 1*B/τ) := by
  have hBp : 0 < B := by linarith
  rw [Real.log_div (by positivity : Real.exp 1*B ≠ 0) hτ.ne',
    Real.log_mul (Real.exp_pos 1).ne' hBp.ne',Real.log_exp]
  linarith [Real.log_nonneg (show 1 ≤ B by linarith), Real.log_nonpos hτ.le hτ1.le]

theorem rescale_log_budget {B τ ζ : ℝ} (hB : 2 ≤ B) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    Real.log (Real.exp 1*B/(ζ*τ)) ≤
      (1+Real.log (1/ζ))*Real.log (Real.exp 1*B/τ) := by
  have hBp : 0 < B := by linarith
  have hL := log_base_budget hB hτ hτ1
  have hZ : 0 ≤ Real.log (1/ζ) := Real.log_nonneg ((le_div_iff₀ hζ).mpr (by simpa using hζ1))
  have hr : Real.exp 1*B/(ζ*τ) = (Real.exp 1*B/τ)*(1/ζ) := by
    field_simp
    <;> ring
  rw [hr,Real.log_mul (by positivity) (by positivity)]
  nlinarith only [mul_nonneg hZ (sub_nonneg.mpr hL)]

theorem conditioned_log_budget {B τ η : ℝ} (hB : 2 ≤ B) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hη : 0 < η) (hη1 : η ≤ 1) :
    Real.log (3*B^2/(η*τ)) ≤
      (Real.log (3/η)+2)*Real.log (Real.exp 1*B/τ) := by
  have hBp : 0 < B := by linarith
  have hL := log_base_budget hB hτ hτ1
  have hp : 0 ≤ Real.log (3/η) :=
    Real.log_nonneg ((le_div_iff₀ hη).mpr (by linarith))
  have hτL := Real.log_nonpos hτ.le hτ1.le
  have hr : 3*B^2/(η*τ) = (3/η)*(B^2/τ) := by
    field_simp
    <;> ring
  rw [hr,Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) hτ.ne',Real.log_pow]
  have hlog : Real.log (Real.exp 1*B/τ) = 1+Real.log B-Real.log τ := by
    rw [Real.log_div (by positivity) hτ.ne',
      Real.log_mul (Real.exp_pos 1).ne' hBp.ne',Real.log_exp]
  have hh := mul_nonneg hp (sub_nonneg.mpr hL)
  rw [hlog] at hh ⊢
  nlinarith only [hh,hτL]

#print axioms rescale_log_budget
#print axioms conditioned_log_budget
end CriticalEntropy

-- Source module SignClamp

open scoped BigOperators
namespace CriticalEntropy

theorem clamp_gap (k y : ℤ) :
    |((y:ℝ)-((k:ℝ)+1/2))-((if k+1 ≤ y then (1:ℝ) else 0)-1/2)| ≤ gap k y := by
  by_cases hy : k+1 ≤ y
  · have h : (k:ℝ)+1 ≤ y := by exact_mod_cast hy
    rw [if_pos hy]
    rw [show (y:ℝ)-((k:ℝ)+1/2) - (1-1/2) = (y:ℝ)-k-1 by ring]
    rw [abs_of_nonneg (by linarith)]
    unfold gap
    nlinarith [sq_nonneg ((y:ℝ)-k-1)]
  · have h0 : y ≤ k := by omega
    have h : (y:ℝ) ≤ k := by exact_mod_cast h0
    rw [if_neg hy]
    rw [show (y:ℝ)-((k:ℝ)+1/2) - (0-1/2) = (y:ℝ)-k by ring]
    rw [abs_of_nonpos (by linarith)]
    unfold gap
    nlinarith [sq_nonneg ((y:ℝ)-k)]

theorem FiniteLaw.abs_E_le_E_abs {R : Type*} [Fintype R] (P : FiniteLaw R) (f : R → ℝ) :
    |P.E f| ≤ P.E (fun r => |f r|) := by
  have hp := P.E_mono (fun r => le_abs_self (f r))
  have hn := P.E_mono (fun r => neg_abs_le (f r))
  have he : P.E (fun r => -|f r|) = -P.E (fun r => |f r|) := by
    have h := P.E_smul (-1) (fun r => |f r|)
    simpa only [neg_one_mul] using h
  rw [he] at hn
  exact abs_le.mpr ⟨hn,hp⟩

theorem integer_sign_mass_control {R : Type*} [Fintype R] (P : FiniteLaw R)
    (x : R → ℤ) (k : ℤ) :
    |P.E (fun r => if k+1 ≤ x r then (1:ℝ) else 0)-1/2| ≤
      |P.E (fun r => (x r:ℝ))-(k+1/2:ℝ)|+P.E (fun r => gap k (x r)) := by
  let f (r : R) : ℝ := (x r:ℝ)-(k+1/2:ℝ)
  let g (r : R) : ℝ := (if k+1 ≤ x r then (1:ℝ) else 0)-1/2
  have h0 : P.E g = P.E f-P.E (fun r => f r-g r) := by
    rw [P.E_sub f g,sub_sub_cancel]
  have h2 := (P.abs_E_le_E_abs (fun r => f r-g r)).trans (P.E_mono (fun r => clamp_gap k (x r)))
  have h' : P.E g = P.E (fun r => if k+1 ≤ x r then (1:ℝ) else 0)-1/2 := by
    unfold g
    rw [P.E_sub,P.E_const]
  rw [← h']
  have h3 : P.E f = P.E (fun r => (x r:ℝ))-(k+1/2:ℝ) := by
    unfold f
    rw [P.E_sub,P.E_const]
  rw [h0,← h3]
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add_left h2 _)

#print axioms integer_sign_mass_control
end CriticalEntropy

-- Source module CoordinateSign

open scoped BigOperators
namespace CriticalEntropy

variable {R : Type*} [Fintype R]

noncomputable def signMass (P : FiniteLaw R) (x : R → ℤ) (c : ℝ) (t : ℤ) : ℝ :=
  P.E (fun r => if (if (t:ℝ)<c then t<x r else x r<t) then 1 else 0)

theorem coordinate_sign_stability (P : FiniteLaw R) (x : R → ℤ)
    (k B : ℤ) (hB : 0 ≤ B) (hk0 : 0 ≤ k) (hk1 : k < B)
    (hx0 : ∀ r, 0 ≤ x r) (hx1 : ∀ r, x r ≤ B) :
    let c := (k:ℝ)+1/2
    let G := P.E (fun r => gap k (x r))
    let b := P.E (fun r => (x r:ℝ))-c
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ 2*(B:ℝ) ∧ e^2 ≤ 68*(G+b^2) ∧
      ∀ t : ℤ, e < |c-t| → (1:ℝ)/8 ≤ signMass P x c t := by
  classical
  intro c G b
  have hG : 0 ≤ G := P.E_nonneg (fun r => gap_nonneg _ _)
  by_cases hl : G+b^2 ≤ 1/64
  · refine ⟨0,le_rfl,by exact_mod_cast (show (0:ℤ) ≤ 2*B by omega),
      by simpa using mul_nonneg (show (0:ℝ) ≤ 68 by norm_num) (add_nonneg hG (sq_nonneg b)), ?_⟩
    intro t ht
    have hG' : G ≤ 1/64 := by nlinarith only [hl,sq_nonneg b]
    have hb : |b| ≤ 1/8 := by
      have hsq : b^2 ≤ (1/8:ℝ)^2 := by nlinarith only [hl,hG]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ (1/8:ℝ))).mp
        (by simpa only [sq_abs] using hsq)
    have hmass := integer_sign_mass_control P x k
    have hdev : |P.E (fun r => if k+1 ≤ x r then (1:ℝ) else 0)-1/2| ≤ 9/64 :=
      hmass.trans (by linarith only [hb,hG'])
    have hLo := (abs_le.mp hdev).1
    have hHi := (abs_le.mp hdev).2
    unfold signMass
    by_cases htc : (t:ℝ)<c
    · simp only [htc,if_true]
      have ht' : t ≤ k := by
        by_contra! hh
        have hh' : (k:ℝ)+1 ≤ t := by exact_mod_cast (show k+1 ≤ t by omega)
        dsimp [c] at htc
        linarith
      have h := P.E_mono (fun r => show
          (if k+1 ≤ x r then (1:ℝ) else 0) ≤ (if t<x r then 1 else 0) from by
        by_cases hnr : k+1 ≤ x r
        · have hh : t<x r := by omega
          simp [hnr,hh]
        · rw [if_neg hnr]; split <;> norm_num)
      linarith only [hLo,h]
    · simp only [htc,if_false]
      have ht' : k+1 ≤ t := by
        by_contra! hh
        have hh' : (t:ℝ) ≤ k := by exact_mod_cast (show t ≤ k by omega)
        dsimp [c] at htc
        linarith [le_of_not_gt htc]
      have h := P.E_mono (fun r => show
          (1-(if k+1 ≤ x r then (1:ℝ) else 0)) ≤ (if x r<t then 1 else 0) from by
        by_cases hnr : k+1 ≤ x r
        · rw [if_pos hnr]; split <;> norm_num
        · have hh : x r<t := by omega
          simp [hnr,hh])
      rw [P.E_sub,P.E_const] at h
      linarith only [hHi,h]
  · let e := 2*Real.sqrt (G+1/4)
    have he : 0 < e := by dsimp [e]; positivity
    have he2 : e^2=4*G+1 := by
      dsimp [e]
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      ring
    have hc0 : 0 ≤ c := by
      dsimp [c]
      have h : (0:ℝ) ≤ k := by exact_mod_cast hk0
      linarith
    have hc1 : c ≤ (B:ℝ) := by
      have hh : (k:ℝ)+1 ≤ B := by exact_mod_cast (show k+1 ≤ B by omega)
      dsimp [c]; linarith
    have hMoment : P.E (fun r => ((x r:ℝ)-c)^2)=G+1/4 := by
      have he := congrArg P.E (show (fun r => gap k (x r)) =
        (fun r => ((x r:ℝ)-c)^2-1/4) by funext r; exact gap_eq_sq _ _)
      rw [P.E_sub,P.E_const] at he
      change G = _ at he
      linarith
    have hMomUpper : P.E (fun r => ((x r:ℝ)-c)^2) ≤ (B:ℝ)^2 := by
      rw [← P.E_const ((B:ℝ)^2)]
      apply P.E_mono
      intro r
      have hh0 : (0:ℝ) ≤ x r := by exact_mod_cast hx0 r
      have hh1 : (x r:ℝ) ≤ B := by exact_mod_cast hx1 r
      nlinarith only [mul_nonneg (show 0 ≤ (B:ℝ)+((x r:ℝ)-c) by linarith)
        (show 0 ≤ (B:ℝ)-((x r:ℝ)-c) by linarith)]
    have heBound : e ≤ 2*(B:ℝ) := by
      have hn : (0:ℝ) ≤ B := by exact_mod_cast hB
      apply (sq_le_sq₀ he.le (by positivity)).mp
      nlinarith only [he2,hMoment,hMomUpper]
    refine ⟨e,he.le,heBound,?_ ,?_⟩
    · rw [he2]
      have hs : 1 ≤ 64*(G+b^2) := by
        have hp := mul_lt_mul_of_pos_left (lt_of_not_ge hl) (show (0:ℝ) < 64 by norm_num)
        norm_num at hp
        exact hp.le
      have hg : 4*G ≤ 4*(G+b^2) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg b)) (by norm_num)
      calc
        _ ≤ 4*(G+b^2)+64*(G+b^2) := add_le_add hg hs
        _ = _ := by ring
    · intro t ht
      have hp : (1:ℝ)/4 ≥ P.E (fun r => if e ≤ |(x r:ℝ)-c| then (1:ℝ) else 0) := by
        have h : (e^2)*P.E (fun r => if e ≤ |(x r:ℝ)-c| then (1:ℝ) else 0) ≤
            P.E (fun r => ((x r:ℝ)-c)^2) := by
          rw [← P.E_smul]
          apply P.E_mono
          intro r
          by_cases hh : e ≤ |(x r:ℝ)-c|
          · rw [if_pos hh,mul_one,← sq_abs ((x r:ℝ)-c)]
            exact (sq_le_sq₀ he.le (abs_nonneg _)).mpr hh
          · rw [if_neg hh,mul_zero]
            positivity
        have heq : G+(1:ℝ)/4 = e^2*(1/4) := by linarith only [he2]
        rw [hMoment,heq] at h
        exact le_of_mul_le_mul_left h (by positivity : 0 < e^2)
      have h : (1-P.E (fun r => if e ≤ |(x r:ℝ)-c| then (1:ℝ) else 0)) ≤ signMass P x c t := by
        have h₀ : P.E (fun r => 1-(if e ≤ |(x r:ℝ)-c| then (1:ℝ) else 0)) =
            1-P.E (fun r => if e ≤ |(x r:ℝ)-c| then (1:ℝ) else 0) := by
          rw [P.E_sub,P.E_const]
        rw [← h₀]
        unfold signMass
        apply P.E_mono
        intro r
        by_cases hr : e ≤ |(x r:ℝ)-c|
        · rw [if_pos hr]
          split <;> split <;> norm_num
        · have hh := abs_lt.mp (lt_of_not_ge hr)
          rw [if_neg hr,sub_zero]
          by_cases htc : (t:ℝ)<c
          · have hfar : e < c-t := by simpa [abs_of_pos (sub_pos.mpr htc)] using ht
            have hx : t<x r := by
              have hr' : (t:ℝ)<x r := by linarith [hh.1]
              exact_mod_cast hr'
            simp [htc,hx]
          · have hfar : e < (t:ℝ)-c := by
              rw [abs_of_nonpos (by linarith [le_of_not_gt htc] : c-(t:ℝ) ≤ 0), neg_sub] at ht
              exact ht
            have hx : x r<t := by
              have hr' : (x r:ℝ)<t := by linarith [hh.2]
              exact_mod_cast hr'
            simp [htc,hx]
      linarith only [hp,h]

#print axioms coordinate_sign_stability
end CriticalEntropy

-- Source module SignProfiles

open scoped BigOperators
namespace CriticalEntropy

variable {R A : Type*} [Fintype R] [Fintype A]

theorem profile_from_gap (P : FiniteLaw R) (x : R → A → ℤ) (k : A → ℤ)
    (B : ℤ) (hm : 0 < Fintype.card A) (hB : 0 ≤ B)
    (hk0 : ∀ i, 0 ≤ k i) (hk1 : ∀ i, k i < B)
    (hx0 : ∀ r i, 0 ≤ x r i) (hx1 : ∀ r i, x r i ≤ B)
    (hV : 1/4 ≤ meanVariance P x) :
    ∃ e : A → ℝ,
      (∀ i, 0 ≤ e i ∧ e i ≤ 2*(B:ℝ)) ∧
      (nL2 e)^2 ≤ 136*gapEnergy P x k ∧
      ∀ i (t : ℤ), e i < |((k i:ℝ)+1/2)-t| →
        (1:ℝ)/8 ≤ signMass P (fun r => x r i) ((k i:ℝ)+1/2) t := by
  classical
  let c (i : A) := (k i:ℝ)+1/2
  let G (i : A) := P.E (fun r => gap (k i) (x r i))
  let b (i : A) := coordinateMean P x i-c i
  have hcoord (i : A) :
      ∃ e : ℝ, 0 ≤ e ∧ e ≤ 2*(B:ℝ) ∧ e^2 ≤ 68*(G i+(b i)^2) ∧
        ∀ t : ℤ, e < |c i-t| → (1:ℝ)/8 ≤ signMass P (fun r => x r i) (c i) t :=
    coordinate_sign_stability P (fun r => x r i) (k i) B hB (hk0 i) (hk1 i)
      (fun r => hx0 r i) (fun r => hx1 r i)
  choose e he0 he1 he2 he3 using hcoord
  refine ⟨e,fun i => ⟨he0 i,he1 i⟩,?_,he3⟩
  have hn : (nL2 b)^2 ≤ gapEnergy P x k := by
    have h := gapEnergy_eq_variance P x k hm
    change gapEnergy P x k = meanVariance P x-1/4+(nL2 b)^2 at h
    linarith
  have ht := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset A)) => he2 i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at ht
  have hh := div_le_div_of_nonneg_right ht (show 0 ≤ (Fintype.card A:ℝ) by positivity)
  rw [nL2_sq]
  rw [mul_div_assoc,add_div] at hh
  change _ ≤ 68*(gapEnergy P x k+(∑ i, (b i)^2)/(Fintype.card A:ℝ)) at hh
  have heB := nL2_sq b
  rw [← heB] at hh
  have h' := hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left hn (gapEnergy P x k)) (by norm_num : (0:ℝ) ≤ 68))
  linarith only [h']

#print axioms profile_from_gap
end CriticalEntropy

-- Source module StabilityTarget

open scoped BigOperators
namespace CriticalEntropy

def VarianceStabilityTarget : Prop :=
  ∃ a₀ C₀ : ℝ, 0 < a₀ ∧ a₀ < 1 ∧ 1 ≤ C₀ ∧
  ∀ (S I : Type) [Fintype S] [Fintype I],
    0 < Fintype.card I →
    ∀ (B d : ℕ), 2 ≤ B → 0 < d →
    ∀ (τ : ℝ), 0 < τ → τ < 1/8 →
    ∀ (x : S → I → ℕ), (∀ r i, x r i ≤ B) →
    (∀ A : Finset (I × ℕ), StrictShatters (Set.range x) A → A.card ≤ d) →
    let X : S → I → ℤ := fun r i => x r i
    let R := (d:ℝ)*Real.log (Real.exp 1*(B:ℝ)/τ)
    (∀ (P : FiniteLaw S) (D : ℝ), τ ≤ D → meanVariance P X = 1/4+D →
      ∃ Q : FiniteLaw S, Dominated Q P (Real.exp (C₀*R)) ∧
        meanVariance Q X ≤ 1/4+(1-a₀)*D) ∧
    (∀ (u : I → ℝ) (k : I → ℤ), (∀ i, 0 ≤ k i ∧ k i < (B:ℤ) ∧
      (k i:ℝ) ≤ u i ∧ u i ≤ (k i:ℝ)+1) →
      ∀ (P : FiniteLaw S) (D K : ℝ), τ ≤ D → 0 ≤ K →
      (∀ r, 0 < P.w r → (nL2 (fun i => (X r i:ℝ)-u i))^2 ≤ 1/4+D) →
      (∀ Q, Dominated Q P (Real.exp ((K+C₀)*R)) → 1/4 ≤ meanVariance Q X) →
      (nL2 (fun i => u i-((k i:ℝ)+1/2)))^2 ≤ C₀*D ∧
      ∀ Q, Dominated Q P (Real.exp (K*R)) →
        ∃ e : I → ℝ, (∀ i, 0 ≤ e i ∧ e i ≤ 10*(B:ℝ)) ∧
          (nL2 e)^2 ≤ C₀*D ∧
          ∀ i (t : ℤ), 1 ≤ t → t < (B:ℤ) →
            e i < |((k i:ℝ)+1/2)-t| →
              (1:ℝ)/8 ≤ signMass Q (fun r => X r i) ((k i:ℝ)+1/2) t)

end CriticalEntropy

-- Source module StabilityFromGap

open scoped BigOperators
namespace CriticalEntropy

theorem stability_from_gap (hGap : GapEnergyTarget) : VarianceStabilityTarget := by
  classical
  obtain ⟨A,C,hA,hC,hGap⟩ := hGap
  let C₂ := (4/3:ℝ)*(C+1/4)
  let ζ : ℝ := 1/8
  let η : ℝ := 1/(8*(C₂+1))
  let C₁ := A*(1+Real.log (1/ζ))
  let U := Real.log (3/η)+2
  let N := 2+2*C₂+4*ζ
  let E := 136*(C₂+2*ζ)
  let C₀ := C₁+U+N+E+1
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
  have hζ : 0 < ζ := by norm_num [ζ]
  have hζ1 : ζ ≤ 1 := by norm_num [ζ]
  have hη : 0 < η := by dsimp [η]; positivity
  have hηsmall : η ≤ 1/2 := by
    apply (div_le_iff₀ (by dsimp [C₂]; positivity : 0 < 8*(C₂+1))).mpr
    linarith
  have hη1 : η ≤ 1 := hηsmall.trans (by norm_num)
  have hC₁ : 0 ≤ C₁ := by
    have h := Real.log_nonneg (show (1:ℝ) ≤ 1/ζ by norm_num [ζ])
    dsimp only [C₁]
    positivity
  have hU : 0 ≤ U := by
    have h := Real.log_nonneg ((le_div_iff₀ hη).mpr (show 1*η ≤ 3 by linarith))
    dsimp [U]
    linarith
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hC₀ : 1 ≤ C₀ := by dsimp [C₀]; linarith
  have hC₁C₀ : C₁ ≤ C₀ := by dsimp [C₀]; linarith
  have hNC₀ : N ≤ C₀ := by dsimp [C₀]; linarith
  have hEC₀ : E ≤ C₀ := by dsimp [C₀]; linarith
  have hξη : 2*C₂*η+2*ζ ≤ 1-η := by
    have hh : 2*C₂*η ≤ 1/4 := by
      dsimp [η]
      rw [← mul_div_assoc, mul_one]
      apply (div_le_iff₀ (by positivity : 0 < 8*(C₂+1))).mpr
      linarith
    calc
      2*C₂*η+2*ζ ≤ (1/4:ℝ)+2*ζ := add_le_add_right hh _
      _ = 1/2 := by norm_num [ζ]
      _ ≤ 1-η := by linarith only [hηsmall]
  refine ⟨η,C₀,hη,(lt_of_le_of_lt hηsmall (by norm_num)),hC₀,?_⟩
  intro S I _ _ hm B d hB hd τ hτ hτ8 x hx hdim
  dsimp only
  let X : S → I → ℤ := fun r i => x r i
  let R := (d:ℝ)*Real.log (Real.exp 1*(B:ℝ)/τ)
  have hB' : (2:ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : (0:ℝ) ≤ B := by positivity
  have hτ1 : τ < 1 := by linarith
  have hR : 1 ≤ R := by
    have hD : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hL := log_base_budget hB' hτ hτ1
    exact (by simpa using mul_le_mul hD hL (show (0:ℝ) ≤ 1 by norm_num) (show (0:ℝ) ≤ d by positivity))
  let ξ := ζ*τ
  have hξ : 0 < ξ := mul_pos hζ hτ
  have hξτ : ξ ≤ τ := by simpa using mul_le_mul_of_nonneg_right hζ1 hτ.le
  have hξ1 : ξ < 1 := hξτ.trans_lt hτ1
  have hRescale : A*(d:ℝ)*Real.log (Real.exp 1*(B:ℝ)/ξ) ≤ C₁*R := by
    have h := mul_le_mul_of_nonneg_left (rescale_log_budget hB' hτ hτ1 hζ hζ1)
      (by positivity : 0 ≤ A*(d:ℝ))
    change A*(d:ℝ)*Real.log (Real.exp 1*(B:ℝ)/ξ) ≤
      (A*(d:ℝ))*((1+Real.log (1/ζ))*Real.log (Real.exp 1*(B:ℝ)/τ)) at h
    simpa only [C₁,R,mul_assoc,mul_left_comm,mul_comm] using h
  have hLocal (P : FiniteLaw S) (u : I → ℝ) (k : I → ℤ)
      (hk : ∀ i, 0 ≤ k i ∧ k i < (B:ℤ) ∧ (k i:ℝ) ≤ u i ∧ u i ≤ (k i:ℝ)+1)
      (r : ℝ) (hr : 0 ≤ r)
      (hDom : ∀ Q, Dominated Q P (Real.exp (C₁*R)) →
        (nL2 (fun i => coordinateMean Q X i-u i))^2 ≤ r) :
      gapEnergy P X k ≤ (1/8)*(nL2 (fun i => u i-((k i:ℝ)+1/2)))^2+C*r+ξ := by
    apply hGap S I hm B d hB hd x hx hdim P u k hk ξ r hξ hξ1 hr
    intro Q hQ
    exact hDom Q (fun r' => (hQ r').trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hRescale) (P.w_nonneg r')))
  constructor
  · intro P D hD hV
    let u := coordinateMean P X
    have hu0 : ∀ i, 0 ≤ u i := fun i => P.E_nonneg (fun r => by positivity)
    have hu1 : ∀ i, u i ≤ B := by
      intro i
      rw [← P.E_const (B:ℝ)]
      exact P.E_mono (fun r => by dsimp [X]; exact_mod_cast hx r i)
    obtain ⟨k,hk⟩ := coordinate_cells (by omega : 0 < B) u hu0 hu1
    have hDB : D ≤ (B:ℝ)^2 := by
      have h0 : meanVariance P X ≤ (B:ℝ)^2 := by
        unfold meanVariance
        rw [← P.E_const ((B:ℝ)^2)]
        apply P.E_mono
        intro r
        have h := bounded_mean_drift_sq P X (B:ℝ) hB0 (fun i => (X r i:ℝ))
          (fun r i => by positivity) (fun r i => by dsimp [X]; exact_mod_cast hx r i)
          (fun i => by positivity) (fun i => by dsimp [X]; exact_mod_cast hx r i)
        convert h using 2 <;> unfold nL2 <;> congr 2 <;>
          apply Finset.sum_congr rfl <;> intro i _ <;> ring
      linarith only [h0,hV]
    let r := 1/4+(1+η)*D
    let S₀ := Finset.univ.filter (fun y => (nL2 (fun i => (X y i:ℝ)-u i))^2 ≤ r)
    have htrim := variance_trim_event P X hB' hη hη1 hτ hD hDB hV
    change η*τ/(3*(B:ℝ)^2) ≤ P.mass S₀ at htrim
    have hm₀ : 0 < P.mass S₀ := (show 0 < η*τ/(3*(B:ℝ)^2) by positivity).trans_le htrim
    let P₀ := P.onEvent S₀ hm₀
    have hsup : ∀ y, 0 < P₀.w y → (nL2 (fun i => (X y i:ℝ)-u i))^2 ≤ 1/4+(1+η)*D :=
      fun y hy => (Finset.mem_filter.mp (P.onEvent_support S₀ hm₀ y hy)).2
    have hD0 : 0 ≤ D := (hτ.trans_le hD).le
    have hsmall : C₂*(2*η*D)+2*ξ ≤ (1-η)*D := by
      dsimp [ξ]
      nlinarith only [mul_le_mul_of_nonneg_right hξη hD0,mul_le_mul_of_nonneg_left hD (show 0 ≤ 2*ζ by positivity)]
    obtain ⟨Q,hQD,hQV⟩ := variance_reduction_of_local_gap P₀ X k u hm hξ.le hD0
      hη.le hη1 (Real.one_le_exp (mul_nonneg hC₁ (by linarith))) hsup
      (hLocal P₀ u k hk (2*η*D) (by positivity)) hsmall
    refine ⟨Q,?_,hQV⟩
    have hP₀ : Dominated P₀ P ((P.mass S₀)⁻¹) := P.onEvent_density S₀ hm₀
    have hQD' := Dominated.trans (Real.exp_pos (C₁*R)).le hQD hP₀
    have hinv : (P.mass S₀)⁻¹ ≤ 3*(B:ℝ)^2/(η*τ) := by
      have ha : 0 < η*τ/(3*(B:ℝ)^2) := by positivity
      have hh := inv_le_inv₀ hm₀ ha |>.mpr htrim
      simpa only [inv_div] using hh
    have hLogU : Real.log (3*(B:ℝ)^2/(η*τ)) ≤ U*R := by
      have h0 : (Real.log (Real.exp 1*(B:ℝ)/τ)) ≤ R := by
        dsimp [R]
        have hD' : (1:ℝ) ≤ d := by exact_mod_cast hd
        have hL := log_base_budget hB' hτ hτ1
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hD' (by linarith)
      exact (conditioned_log_budget hB' hτ hτ1 hη hη1).trans (mul_le_mul_of_nonneg_left h0 hU)
    have hsU : 3*(B:ℝ)^2/(η*τ) ≤ Real.exp (U*R) := by
      simpa [Real.exp_log (by positivity : 0 < 3*(B:ℝ)^2/(η*τ))] using Real.exp_le_exp.mpr hLogU
    intro y
    refine (hQD' y).trans (mul_le_mul_of_nonneg_right ?_ (P.w_nonneg y))
    have hcoef : Real.exp (C₁*R)*(P.mass S₀)⁻¹ ≤
        Real.exp (C₁*R)*Real.exp (U*R) :=
      mul_le_mul_of_nonneg_left (hinv.trans hsU) (Real.exp_pos _).le
    rw [← Real.exp_add] at hcoef
    refine hcoef.trans (Real.exp_le_exp.mpr ?_)
    have hh := mul_le_mul_of_nonneg_right (show C₁+U≤C₀ by dsimp [C₀]; linarith) (show 0 ≤ R by linarith)
    change C₁*R+U*R ≤ C₀*R
    simpa only [add_mul] using hh
  · intro u k hk P D K hD hK hsup hFloor
    have hD0 : 0 ≤ D := (hτ.trans_le hD).le
    have hpart (P' : FiniteLaw S) (hP' : Dominated P' P (Real.exp (K*R))) :
        (nL2 (fun i => u i-((k i:ℝ)+1/2)))^2 ≤ N*D ∧
        gapEnergy P' X k ≤ (C₂+2*ζ)*D ∧ 1/4 ≤ meanVariance P' X := by
      have hVar (Q : FiniteLaw S) (hQ : Dominated Q P' (Real.exp (C₁*R))) : 1/4 ≤ meanVariance Q X := by
        apply hFloor Q
        have hcomp := Dominated.trans (Real.exp_pos (C₁*R)).le hQ hP'
        intro r
        refine (hcomp r).trans (mul_le_mul_of_nonneg_right ?_ (P.w_nonneg r))
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        change C₁*R+K*R ≤ (K+C₀)*R
        rw [add_mul,add_comm (K*R)]
        exact add_le_add_right (mul_le_mul_of_nonneg_right hC₁C₀ (show 0 ≤ R by linarith)) _
      have hDrift (Q : FiniteLaw S) (hQ : Dominated Q P' (Real.exp (C₁*R))) :
          (nL2 (fun i => coordinateMean Q X i-u i))^2 ≤ D := by
        have hDom := Dominated.trans (Real.exp_pos (C₁*R)).le hQ hP'
        have hh := restricted_variance_drift P Q X u (1/4+D) (1/4)
          (Real.exp (C₁*R)*Real.exp (K*R)) hDom (hVar Q hQ) hsup
        linarith only [hh]
      have hp := hVar P' (dom_self P' (Real.one_le_exp (mul_nonneg hC₁ (by linarith))))
      have hg := (variance_gap_master_of_bound P' X k u hm D C ξ hξ.le hp
        (hDrift P' (dom_self P' (Real.one_le_exp (mul_nonneg hC₁ (by linarith)))))
        (hLocal P' u k hk D hD0 hDrift))
      have hh : ξ ≤ ζ*D := mul_le_mul_of_nonneg_left hD hζ.le
      have hg2 : gapEnergy P' X k ≤ C₂*D+2*ξ := hg.2
      have hg3 : gapEnergy P' X k ≤ (C₂+2*ζ)*D := by
        calc
          _ ≤ C₂*D+2*ξ := hg2
          _ ≤ C₂*D+2*(ζ*D) := add_le_add_left
            (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤2)) (C₂*D)
          _ = (C₂+2*ζ)*D := by ring
      refine ⟨hg.1.trans ?_,hg3,hp⟩
      calc
        _ ≤ 2*D+2*((C₂+2*ζ)*D) := add_le_add_left (mul_le_mul_of_nonneg_left hg3 (by norm_num)) _
        _ = N*D := by dsimp [N]; ring
    have hP := hpart P (dom_self P (Real.one_le_exp (mul_nonneg hK (by linarith))))
    refine ⟨hP.1.trans (mul_le_mul_of_nonneg_right hNC₀ hD0),fun Q hQ => ?_⟩
    have hQ' := hpart Q hQ
    obtain ⟨e,he,henergy,hsign⟩ := profile_from_gap Q X k (B:ℤ) hm (by positivity)
      (fun i => (hk i).1) (fun i => (hk i).2.1)
      (fun r i => by positivity) (fun r i => by dsimp [X]; exact_mod_cast hx r i) hQ'.2.2
    refine ⟨e,fun i => ⟨(he i).1,(he i).2.trans (by push_cast; linarith)⟩,?_,?_⟩
    · exact henergy.trans ((mul_le_mul_of_nonneg_left hQ'.2.1 (by norm_num)).trans
        (by dsimp [E] at hEC₀; nlinarith only [mul_le_mul_of_nonneg_right hEC₀ hD0]))
    · intro i t _ _ ht
      exact hsign i t ht

#print axioms stability_from_gap
end CriticalEntropy
