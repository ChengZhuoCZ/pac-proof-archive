import VarianceStabilityProof
import CenterStatement
import HighMassTarget

-- Source module MassLevels

open scoped BigOperators
namespace CriticalEntropy

theorem stable_mass_level (J : ℕ) (D : ℕ → ℝ) (τ M : ℝ)
    (hτ : 0 < τ) (hlow : τ < D J) (hhi : D 0 ≤ M)
    (hJ : M ≤ (2:ℝ)^J*τ) :
    ∃ j < J, D j ≤ 2*D (j+1) := by
  by_contra! hf
  have hiter : ∀ j ≤ J, (2:ℝ)^j * D j ≤ D 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hs := mul_le_mul_of_nonneg_left (hf j (by omega)).le
        (show 0 ≤ (2:ℝ)^j by positivity)
      rw [pow_succ, mul_assoc]
      exact hs.trans (ih (by omega))
  have hs := mul_lt_mul_of_pos_left hlow (show 0 < (2:ℝ)^J by positivity)
  exact (not_lt_of_ge hhi) (hJ.trans_lt (hs.trans_le (hiter J le_rfl)))

noncomputable def massLevel (J j : ℕ) : ℝ :=
  1/4 + (j:ℝ)/(4*(J:ℝ))

theorem massLevel_bounds {J j : ℕ} (hJ : 0 < J) (hj : j ≤ J) :
    1/4 ≤ massLevel J j ∧ massLevel J j ≤ 1/2 := by
  unfold massLevel
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have hd : (0:ℝ) < 4*(J:ℝ) := by positivity
    have h : (j:ℝ)/(4*(J:ℝ)) ≤ 1/4 := (div_le_iff₀ hd).mpr (by
      have h' : (j:ℝ) ≤ J := by exact_mod_cast hj
      linarith)
    linarith

theorem massLevel_succ {J j : ℕ} (hJ : 0 < J) :
    massLevel J (j+1) - massLevel J j = 1/(4*(J:ℝ)) := by
  unfold massLevel
  push_cast
  ring

#print axioms stable_mass_level
end CriticalEntropy

-- Source module ApproxProfiles

open scoped BigOperators
namespace CriticalEntropy

variable {S P : Type*} [Fintype S]

noncomputable def localProfile (ok : S → P → Prop) (f : P → ℝ) (s : S) : ℝ :=
  sInf {a | ∃ p, ok s p ∧ f p = a}

theorem localProfile_le (ok : S → P → Prop) (f : P → ℝ)
    (s : S) (p : P) (hp : ok s p) (lo : ℝ) (hl : ∀ q, ok s q → lo ≤ f q) :
    localProfile ok f s ≤ f p := by
  apply csInf_le
  · exact ⟨lo, fun a ⟨q,hq,he⟩ => he ▸ hl q hq⟩
  · exact ⟨p,hp,rfl⟩

theorem localProfile_approx (ok : S → P → Prop) (f : P → ℝ)
    (s : S) (h : ∃ p, ok s p) {y : ℝ} (hy : localProfile ok f s < y) :
    ∃ p, ok s p ∧ f p < y := by
  by_contra! hn
  have hv : Set.Nonempty {a | ∃ p, ok s p ∧ f p = a} := by
    obtain ⟨p,hp⟩ := h
    exact ⟨f p,p,hp,rfl⟩
  have hh : y ≤ localProfile ok f s := le_csInf hv (by
    rintro _ ⟨p,hp,rfl⟩
    exact hn p hp)
  linarith

theorem localProfile_bounds (ok : S → P → Prop) (f : P → ℝ)
    (s : S) (h : ∃ p, ok s p) (lo hi : ℝ)
    (hb : ∀ p, ok s p → lo ≤ f p ∧ f p ≤ hi) :
    lo ≤ localProfile ok f s ∧ localProfile ok f s ≤ hi := by
  obtain ⟨p,hp⟩ := h
  exact ⟨le_csInf ⟨f p,p,hp,rfl⟩ (by rintro _ ⟨q,hq,rfl⟩; exact (hb q hq).1),
    (localProfile_le ok f s p hp lo (fun q hq => (hb q hq).1)).trans (hb p hp).2⟩

theorem best_profile (T : Finset S) (hT : T.Nonempty) (ok : S → P → Prop)
    (f : P → ℝ) : ∃ s ∈ T, ∀ t ∈ T, localProfile ok f t ≤ localProfile ok f s :=
  Finset.exists_max_image T (localProfile ok f) hT

#print axioms localProfile_approx
#print axioms best_profile
end CriticalEntropy

-- Source module VarianceIteration

namespace CriticalEntropy

variable {S : Type*} [Fintype S]

theorem dominated_exp_add {P Q H : FiniteLaw S} {a b t : ℝ}
    (h₁ : Dominated H Q (Real.exp (a*t))) (h₂ : Dominated Q P (Real.exp (b*t))) :
    Dominated H P (Real.exp ((a+b)*t)) := by
  have h := Dominated.trans (Real.exp_pos _).le h₁ h₂
  simpa only [add_mul,Real.exp_add] using h

theorem dominated_exp_mono {P Q : FiniteLaw S} {a b t : ℝ} (hab : a ≤ b) (ht : 0 ≤ t)
    (h : Dominated Q P (Real.exp (a*t))) : Dominated Q P (Real.exp (b*t)) :=
  fun r => (h r).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab ht)) (P.w_nonneg r))

theorem iterate_variance_drop (μ : FiniteLaw S) (F : FiniteLaw S → ℝ) (D M B θ τ t : ℝ)
    (hθ : 0 ≤ θ)
    (hstep : ∀ P, τ ≤ F P → ∃ Q, Dominated Q P (Real.exp (B*t)) ∧ F Q ≤ θ*F P)
    (j : ℕ)
    (hfloor : ∀ P, Dominated P μ (Real.exp ((M+(j:ℝ)*B)*t)) → τ ≤ F P)
    (hB : 0 ≤ B) (ht : 0 ≤ t)
    (P : FiniteLaw S) (hP : Dominated P μ (Real.exp (M*t))) (hD : F P ≤ D) :
    ∃ Q, Dominated Q μ (Real.exp ((M+(j:ℝ)*B)*t)) ∧
      Dominated Q P (Real.exp (((j:ℝ)*B)*t)) ∧ F Q ≤ θ^j*D := by
  induction j with
  | zero =>
    exact ⟨P,by simpa using hP,by simpa using dom_self P (show (1:ℝ)≤1 from le_rfl),by simpa using hD⟩
  | succ j ih =>
    have hj : M+(j:ℝ)*B ≤ M+((j+1:ℕ):ℝ)*B := by
      push_cast
      linarith
    obtain ⟨Q,hQ,hQP,hF⟩ := ih
      (fun Q hQ => hfloor Q (dominated_exp_mono hj ht hQ))
    obtain ⟨Q',hQQ',hF'⟩ := hstep Q (hfloor Q (dominated_exp_mono hj ht hQ))
    have he₁ : B+(M+(j:ℝ)*B) = M+((j+1:ℕ):ℝ)*B := by push_cast; ring
    have he₂ : B+(j:ℝ)*B = ((j+1:ℕ):ℝ)*B := by push_cast; ring
    refine ⟨Q',?_,?_,?_⟩
    · exact he₁ ▸ dominated_exp_add hQQ' hQ
    · exact he₂ ▸ dominated_exp_add hQQ' hQP
    · have hh := hF'.trans (mul_le_mul_of_nonneg_left hF hθ)
      simpa only [pow_succ', mul_assoc] using hh 

#print axioms iterate_variance_drop
end CriticalEntropy

-- Source module StableParameters

namespace CriticalEntropy

theorem choose_mass_stability_parameters {a₀ C₀ δ₀ : ℝ}
    (ha : 0 < a₀) (ha' : a₀ < 1) (hC : 1 ≤ C₀) (hδ : 0 < δ₀) :
    ∃ ρ : ℝ, ∃ j₀ : ℕ, 0 < ρ ∧ ρ ≤ 1/16 ∧
      2*C₀*ρ ≤ δ₀/16 ∧ Real.sqrt (2*C₀*ρ) ≤ 1/4 ∧
      3*(1-a₀)^j₀ ≤ ρ := by
  let ρ := min (1/16:ℝ) (min (δ₀/(32*C₀)) (1/(32*C₀)))
  have hC' : 0 < C₀ := by linarith
  have hp : 0 < ρ := by dsimp [ρ]; positivity
  have hδ' : ρ ≤ δ₀/(32*C₀) := (min_le_right _ _).trans (min_le_left _ _)
  have h16 : ρ ≤ 1/(32*C₀) := (min_le_right _ _).trans (min_le_right _ _)
  have hhδ := (le_div_iff₀ (show 0 < 32*C₀ by positivity)).mp hδ'
  have hh16 := (le_div_iff₀ (show 0 < 32*C₀ by positivity)).mp h16
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < ρ/3 by positivity)
    (show 1-a₀ < 1 by linarith)
  refine ⟨ρ,j,hp,min_le_left _ _,?_,?_,?_⟩
  · nlinarith only [hhδ]
  · apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · nlinarith only [hh16]
  · linarith

#print axioms choose_mass_stability_parameters
end CriticalEntropy

-- Source module MassScale

namespace CriticalEntropy

theorem mass_scale (B τ : ℝ) (hB : 2 ≤ B) (hτ : 0 < τ) (ht : τ < 1/8)
    (d : ℕ) (hd : 0 < d) :
    let z := B/τ
    let R := (d:ℝ)*Real.log (Real.exp 1*z)
    let J := ⌈B^2/τ⌉₊
    0 < R ∧ 0 < J ∧ B^2 ≤ (2:ℝ)^J*τ ∧
      Real.exp (-2*R) ≤ 2*τ ∧ (4*(J:ℝ)) ≤ Real.exp (4*R) := by
  intro z R J
  have hBp : 0 < B := by linarith
  have hz : 0 < z := by dsimp [z]; positivity
  have hz1 : 2 ≤ z := (le_div_iff₀ hτ).mpr (by linarith)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hEz : 1 < Real.exp 1*z := by nlinarith only [hz1,mul_le_mul_of_nonneg_right he hz.le]
  have hlog : 0 < Real.log (Real.exp 1*z) := Real.log_pos hEz
  have hR : Real.log (Real.exp 1*z) ≤ R := by
    simpa [R] using mul_le_mul_of_nonneg_right hd' hlog.le
  have hRpos := hlog.trans_le hR
  have hJ1 : B^2/τ ≤ J := Nat.le_ceil _
  have hJp : 0 < J := by
    exact_mod_cast ((show 0 < B^2/τ by positivity).trans_le hJ1)
  have hpow (j : ℕ) : (j:ℝ) ≤ (2:ℝ)^j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      have hp : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
      push_cast
      rw [pow_succ]
      linarith
  have hBpow := (div_le_iff₀ hτ).mp (hJ1.trans (hpow J))
  have hzE : z ≤ Real.exp R := by
    have hm := Real.exp_le_exp.mpr hR
    rw [Real.exp_log (by positivity)] at hm
    exact (by simpa using mul_le_mul_of_nonneg_right he hz.le : z ≤ Real.exp 1*z).trans hm
  -- Since z≥2, the negative-exponent term is at most 1/z.
  have hEe : 1 ≤ Real.exp R := Real.one_le_exp hRpos.le
  have hEx : Real.exp (-2*R) ≤ 1/z := by
    rw [show -2*R = -(R+R) by ring,Real.exp_neg,Real.exp_add,one_div]
    exact (inv_le_inv₀ (by positivity : 0 < Real.exp R*Real.exp R) hz).mpr
      (hzE.trans (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hEe (Real.exp_pos R).le))
  have hzsmall : 1/z ≤ 2*τ := by
    change 1/(B/τ) ≤ 2*τ
    rw [one_div_div]
    apply (div_le_iff₀ hBp).mpr
    nlinarith only [mul_nonneg hτ.le (show 0 ≤ 2*B-1 by linarith)]
  have hJ2 : (J:ℝ) ≤ B^2/τ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hz2 : B^2/τ ≤ z^2 := by
    have hpτ : τ^2 ≤ τ := by
      nlinarith only [mul_nonneg hτ.le (show 0 ≤ 1-τ by linarith)]
    rw [show z^2 = B^2/τ^2 by dsimp [z]; rw [div_pow]]
    exact div_le_div_of_nonneg_left (sq_nonneg B) (pow_pos hτ 2) hpτ
  have hpoly : 4*(J:ℝ) ≤ z^4 := by
    have hzsq : 4 ≤ z^2 := by nlinarith
    have hp := mul_nonneg (sub_nonneg.mpr hzsq) (show 0 ≤ z^2 by positivity)
    have hp' := mul_nonneg (sub_nonneg.mpr hzsq) (show 0 ≤ z^2+1 by positivity)
    -- Use the extra gap z ≥ 3, available since τ<1/8 and B≥2.
    have hz3 : 3 ≤ z := (le_div_iff₀ hτ).mpr (by linarith)
    have hzsq' : 9 ≤ z^2 := by nlinarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr hzsq') (sq_nonneg z),hJ2,hz2,hzsq']
  have hpowR := pow_le_pow_left₀ hz.le hzE 4
  rw [← Real.exp_nat_mul] at hpowR
  exact ⟨hRpos,hJp,hBpow,hEx.trans hzsmall,hpoly.trans (by norm_num at hpowR ⊢; exact hpowR)⟩

#print axioms mass_scale
end CriticalEntropy

-- Source module MassProfile

open scoped BigOperators
namespace CriticalEntropy

theorem stable_law_profile {S : Type*} [Fintype S]
    (P : FiniteLaw S) (ok : Finset S → FiniteLaw S → Prop) (F : FiniteLaw S → ℝ)
    (J : ℕ) (τ M : ℝ) (hJ : 0 < J) (hτ : 0 < τ) (hp : M ≤ (2:ℝ)^J*τ)
    (hfeas : ∀ U, 1/4 ≤ P.mass U → ∃ Q, ok U Q)
    (hb : ∀ U Q, ok U Q → τ ≤ F Q ∧ F Q ≤ M) :
    ∃ (v b D : ℝ) (U : Finset S), b = 1/(4*(J:ℝ)) ∧
      1/4 ≤ v-b ∧ v ≤ 1/2 ∧ τ ≤ D ∧ D ≤ M ∧
      v ≤ P.mass U ∧ (∀ Q, ok U Q → D ≤ F Q) ∧
      (∀ U', v-b ≤ P.mass U' → ∃ Q, ok U' Q ∧ F Q ≤ 3*D) := by
  classical
  let W (j : ℕ) := (Finset.univ : Finset (Finset S)).filter (fun U => massLevel J j ≤ P.mass U)
  have hW j (hj : j ≤ J) : (W j).Nonempty := by
    refine ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    rw [show P.mass Finset.univ = 1 from P.w_sum]
    exact (massLevel_bounds hJ hj).2.trans (by norm_num)
  let Uw (j : ℕ) : Finset S := if h : j ≤ J then
    Classical.choose (best_profile (W j) (hW j h) ok F) else Finset.univ
  have hUw j (hj : j ≤ J) : Uw j ∈ W j ∧
      ∀ U ∈ W j, localProfile ok F U ≤ localProfile ok F (Uw j) := by
    simpa only [Uw,dif_pos hj] using Classical.choose_spec (best_profile (W j) (hW j hj) ok F)
  let e (j : ℕ) := localProfile ok F (Uw j)
  have hE j (hj : j ≤ J) : τ ≤ e j ∧ e j ≤ M := by
    have hm := (Finset.mem_filter.mp (hUw j hj).1).2
    exact localProfile_bounds ok F (Uw j) (hfeas _ ((massLevel_bounds hJ hj).1.trans hm))
      τ M (hb _)
  -- A strict weakening of the lower endpoint allows multiplicative slack but
  -- avoids assuming attainment of the inside infimum.
  have hstep : ∃ j < J, e j ≤ (5/2:ℝ)*e (j+1) := by
    by_contra! hn
    have hit : ∀ j ≤ J, (5/2:ℝ)^j*e j ≤ e 0 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        have hs := mul_le_mul_of_nonneg_left (hn j (by omega)).le
          (show 0 ≤ (5/2:ℝ)^j by positivity)
        rw [pow_succ,mul_assoc]
        exact hs.trans (ih (by omega))
    have hs : (2:ℝ)^J < (5/2:ℝ)^J :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hJ)
    have hz := mul_lt_mul_of_pos_right hs hτ
    have he := mul_le_mul_of_nonneg_left (hE J le_rfl).1 (show 0 ≤ (5/2:ℝ)^J by positivity)
    exact (not_lt_of_ge (hE 0 (by omega)).2) (hp.trans_lt (hz.trans_le (he.trans (hit J le_rfl))))
  obtain ⟨j,hj,hst⟩ := hstep
  have hj' : j+1 ≤ J := by omega
  let v := massLevel J (j+1)
  let b := 1/(4*(J:ℝ))
  let U := Uw (j+1)
  let D := e (j+1)
  have heq : v-b = massLevel J j := by
    have hh := massLevel_succ (j := j) hJ
    linarith only [hh]
  refine ⟨v,b,D,U,rfl,?_,(massLevel_bounds hJ hj').2,
    (hE (j+1) hj').1,(hE (j+1) hj').2,(Finset.mem_filter.mp (hUw (j+1) hj').1).2,?_,?_⟩
  · rw [heq]
    exact (massLevel_bounds hJ hj.le).1
  · intro Q hQ
    exact localProfile_le ok F U Q hQ τ (fun Q hQ => (hb U Q hQ).1)
  · intro U' hU'
    rw [heq] at hU'
    have hmem : U' ∈ W j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hU'⟩
    have hh := ((hUw j hj.le).2 _ hmem).trans hst
    have hD : 0 < D := hτ.trans_le (hE (j+1) hj').1
    obtain ⟨Q,hQ,hF⟩ := localProfile_approx ok F U'
      (hfeas _ ((massLevel_bounds hJ hj.le).1.trans hU'))
      (show localProfile ok F U' < 3*D by linarith only [hh,hD])
    exact ⟨Q,hQ,hF.le⟩

#print axioms stable_law_profile
end CriticalEntropy

-- Source module MassCondition

open scoped BigOperators
namespace CriticalEntropy
variable {S : Type*} [Fintype S] [DecidableEq S]

theorem event_dom_exp (P : FiniteLaw S) (U : Finset S) (hU : 0 < P.mass U)
    (R : ℝ) (ha : Real.exp (-R) ≤ P.mass U) :
    Dominated (P.onEvent U hU) P (Real.exp R) := by
  have hb := (inv_le_inv₀ hU (Real.exp_pos _) ).mpr ha
  rw [← Real.exp_neg,neg_neg] at hb
  intro s
  exact (P.onEvent_density U hU s).trans (mul_le_mul_of_nonneg_right hb (P.w_nonneg s))

theorem markov_for_condition (P : FiniteLaw S) (f : S → ℝ)
    (hf : ∀ s, 0 ≤ f s) {D τ R : ℝ} (hτ : 0 < τ) (hτ' : τ < 1/8) (hD : τ ≤ D)
    (hscale : Real.exp (-2*R) ≤ 2*τ)
    (hF : P.E f ≤ 1/4+D) :
    Real.exp (-2*R) ≤ P.mass (Finset.univ.filter (fun s => f s ≤ 1/4+2*D)) := by
  classical
  have hDp : 0 < D := hτ.trans_le hD
  have hp : 0 < 1/4+2*D := by positivity
  have hh := P.high_mass_of_mean_bound f hf hp hF
  have he : 1-(1/4+D)/(1/4+2*D) = D/(1/4+2*D) := by field_simp <;> ring
  rw [he] at hh
  have hs : 2*τ ≤ τ/(1/4+2*τ) := (le_div_iff₀ (by positivity)).mpr (by
    nlinarith only [mul_nonneg hτ.le (show 0 ≤ 1/8-τ by linarith)])
  have hmono : τ/(1/4+2*τ) ≤ D/(1/4+2*D) :=
    (div_le_div_iff₀ (by positivity) hp).mpr (by nlinarith only [hD])
  exact hscale.trans (hs.trans (hmono.trans hh))

#print axioms event_dom_exp
#print axioms markov_for_condition
end CriticalEntropy

-- Source module MassUnion

open scoped BigOperators
namespace CriticalEntropy.FiniteLaw

variable {S I : Type*} [Fintype S]

theorem mass_mono_finset (P : FiniteLaw S) {U V : Finset S} (h : U ⊆ V) :
    P.mass U ≤ P.mass V := by
  classical
  unfold mass
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun a _ _ => P.w_nonneg a)

theorem mass_sdiff_partition [DecidableEq S] (P : FiniteLaw S) (U V : Finset S) :
    P.mass (U \ V)+P.mass (U∩V)=P.mass U := by
  unfold mass
  rw [← Finset.sum_union]
  · congr 1
    ext a
    simp <;> tauto
  · apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp hb).2

theorem mass_biUnion_le [DecidableEq S] (P : FiniteLaw S) (T : Finset I) (V : I → Finset S) :
    P.mass (T.biUnion V) ≤ ∑ i ∈ T, P.mass (V i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [mass]
  | insert a T ha ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert ha]
    have hp := P.mass_sdiff_partition (V a) (T.biUnion V)
    have hp' := P.mass_sdiff_partition (V a ∪ T.biUnion V) (T.biUnion V)
    rw [Finset.union_inter_cancel_right] at hp'
    have he : (V a ∪ T.biUnion V) \ T.biUnion V = V a \ T.biUnion V := by
      ext s
      simp <;> tauto
    rw [he] at hp'
    have hn : 0 ≤ P.mass (V a ∩ T.biUnion V) :=
      Finset.sum_nonneg (fun s _ => P.w_nonneg s)
    linarith

theorem hit_mass_pigeonhole [DecidableEq S] (P : FiniteLaw S) (U : Finset S)
    (T : Finset I) (V : I → Finset S) (v b K : ℝ)
    (hb : 0 < b) (hK : 0 < K) (hU : v ≤ P.mass U) (hT : (T.card:ℝ) ≤ K)
    (hh : ∀ U' ⊆ U, v-b ≤ P.mass U' → ∃ i ∈ T, (U'∩V i).Nonempty) :
    ∃ i ∈ T, b/K ≤ P.mass (U∩V i) := by
  classical
  let W := T.biUnion V
  have hleft : P.mass (U \ W) < v-b := by
    by_contra! h
    obtain ⟨i,hi,s,hs⟩ := hh (U \ W) (Finset.sdiff_subset) h
    have ⟨h₁,h₂⟩ := Finset.mem_inter.mp hs
    exact (Finset.mem_sdiff.mp h₁).2 (Finset.mem_biUnion.mpr ⟨i,hi,h₂⟩)
  have hpart := P.mass_sdiff_partition U W
  have hlarge : b < P.mass (U∩W) := by linarith
  have he : U∩W = T.biUnion (fun i => U∩V i) := by
    ext s
    simp [W,Finset.mem_biUnion] <;> aesop
  rw [he] at hlarge
  by_contra! hn
  have hs : P.mass (T.biUnion (fun i => U∩V i)) ≤ (T.card:ℝ)*(b/K) := by
    refine (P.mass_biUnion_le T (fun i => U∩V i)).trans ?_
    simpa using Finset.sum_le_sum (fun i hi => (hn i hi).le)
  have hc := mul_le_mul_of_nonneg_right hT (div_nonneg hb.le hK.le)
  have hk : K*(b/K) = b := by field_simp
  linarith

#print axioms hit_mass_pigeonhole
end CriticalEntropy.FiniteLaw

-- Source module PackedBall

open scoped BigOperators
namespace CriticalEntropy

theorem near_center_low_variance {S I : Type*} [Fintype S] [Fintype I]
    (P : FiniteLaw S) (x : S → I → ℤ) (u c y : I → ℝ) {ρ D : ℝ}
    (hρ : ρ ≤ 1/16) (hD : 0 ≤ D)
    (hm : u = coordinateMean P x) (hv : meanVariance P x ≤ 1/4+ρ*D)
    (huc : nL2 (fun i => u i-c i) ≤ Real.sqrt D/4)
    (hcy : nL2 (fun i => c i-y i) ≤ Real.sqrt D/4) :
    meanAround P x y ≤ 1/4+D/2 := by
  have hh := (nL2_triangle (fun i => u i-c i) (fun i => c i-y i)).trans
    (add_le_add huc hcy)
  have he : (fun i => (u i-c i)+(c i-y i)) = (fun i => u i-y i) := by
    funext i
    ring
  rw [he] at hh
  have h := pow_le_pow_left₀ (nL2_nonneg _) hh 2
  have hs : (Real.sqrt D)^2 = D := Real.sq_sqrt hD
  have hd : ρ*D ≤ (1/16:ℝ)*D := mul_le_mul_of_nonneg_right hρ hD
  rw [meanAround_variance, ← hm]
  nlinarith only [h,hs,hd,hv,hD]

theorem some_support_inside_ball {S I : Type*} [Fintype S] [Fintype I]
    (P : FiniteLaw S) (x : S → I → ℤ) (y : I → ℝ) (r : ℝ)
    (h : meanAround P x y ≤ r) :
    ∃ s, 0 < P.w s ∧ (nL2 (fun i => (x s i:ℝ)-y i))^2 ≤ r := by
  classical
  let f : S → ℝ := fun s => (nL2 (fun i => (x s i:ℝ)-y i))^2
  by_contra! hn
  obtain ⟨s,hs⟩ : ∃ s, 0 < P.w s := by
    by_contra! h
    have hz : ∑ s, P.w s = 0 := Finset.sum_eq_zero (fun s _ => le_antisymm (h s) (P.w_nonneg s))
    linarith [P.w_sum]
  have hh : P.E (fun _ => r) < P.E f := by
    unfold FiniteLaw.E
    apply Finset.sum_lt_sum
    · intro q _
      by_cases hq : 0 < P.w q
      · exact mul_le_mul_of_nonneg_left (hn q hq).le hq.le
      · have hz := le_antisymm (le_of_not_gt hq) (P.w_nonneg q)
        simp [hz]
    · exact ⟨s,Finset.mem_univ _,mul_lt_mul_of_pos_left (hn s hs) hs⟩
  rw [P.E_const] at hh
  exact (not_lt_of_ge h) hh

#print axioms near_center_low_variance
#print axioms some_support_inside_ball
end CriticalEntropy

-- Source module PackingExtraction

open scoped BigOperators
namespace CriticalEntropy

variable {I : Type*} [Fintype I]

theorem extract_maximal_packing (d : I → I → ℝ) (σ : ℝ)
    (hd : ∀ a b, d a b = d b a) (hσ : ∀ a, d a a ≤ σ) :
    ∃ T : Finset I,
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → σ < d a b) ∧
      (∀ a, ∃ b ∈ T, d a b ≤ σ) := by
  classical
  let sep (T : Finset I) := ∀ a ∈ T, ∀ b ∈ T, a ≠ b → σ < d a b
  let pool := (Finset.univ : Finset (Finset I)).filter sep
  have h0 : (∅ : Finset I) ∈ pool := by
    simp [pool,sep]
  obtain ⟨T,hT,hmax⟩ := Finset.exists_max_image pool Finset.card ⟨_,h0⟩
  have hs := (Finset.mem_filter.mp hT).2
  refine ⟨T,hs,?_⟩
  intro a
  by_contra! ha
  have hna : a ∉ T := fun h => (not_lt_of_ge (hσ a)) (ha _ h)
  have hh : insert a T ∈ pool := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro i hi j hj hij
    simp only [Finset.mem_insert] at hi hj
    obtain rfl | hi := hi <;> obtain rfl | hj := hj
    · exact (hij rfl).elim
    · exact ha _ hj
    · rw [hd]; exact ha _ hi
    · exact hs _ hi _ hj hij
  have h := hmax _ hh
  rw [Finset.card_insert_of_not_mem hna] at h
  omega

#print axioms extract_maximal_packing
end CriticalEntropy

-- Source module ConditionalSignBridge

open scoped BigOperators
namespace CriticalEntropy
open CenterCount

variable {S : Type*} [Fintype S] [DecidableEq S] {m B : ℕ}

theorem conditional_mass_scale (P : FiniteLaw S) (U V : Finset S) (hp : 0 < P.mass U) :
    (P.onEvent U hp).mass V = P.mass (U∩V)/P.mass U := by
  classical
  unfold FiniteLaw.mass FiniteLaw.onEvent
  change (∑ r ∈ V, if r ∈ U then P.w r/P.mass U else 0) = _
  rw [← Finset.sum_filter]
  simp only [div_eq_mul_inv,←Finset.sum_mul]
  have he : V.filter (fun r => r ∈ U) = U∩V := by
    ext r
    simp [and_comm]
  rw [he] <;> rfl

theorem strictTest_as_int (x : S → Fin m → ℕ) (c : Fin m → Fin B)
    (j : Test m B) (r : S) :
    CenterCount.strictTest x j
        (decide ((j.2.val.val:ℝ) < centerVal c j.1)) r ↔
      (if (j.2.val.val:ℝ) < centerVal c j.1 then
        (j.2.val.val:ℤ) < (x r j.1:ℤ) else (x r j.1:ℤ) < (j.2.val.val:ℤ)) := by
  by_cases h : (j.2.val.val:ℝ) < centerVal c j.1 <;> simp [CenterCount.strictTest,h]

theorem conditioned_sign_mass (P : FiniteLaw S) (x : S → Fin m → ℕ) (c : Fin m → Fin B)
    (T : Finset (Test m B × Bool)) (j : Test m B) (hp : 0 < P.mass (signedEvent x T)) :
    signMass (P.onEvent (signedEvent x T) hp) (fun r => (x r j.1:ℤ)) (centerVal c j.1)
      (j.2.val.val:ℤ) =
    weightMass P (signedEvent x (insert (j, decide ((j.2.val.val:ℝ) < centerVal c j.1)) T)) /
      weightMass P (signedEvent x T) := by
  classical
  let b := decide ((j.2.val.val:ℝ) < centerVal c j.1)
  let U := signedEvent x T
  let V := Finset.univ.filter (CenterCount.strictTest x j b)
  have hV : ∀ r, r ∈ V ↔ (if (j.2.val.val:ℝ) < centerVal c j.1 then
        (j.2.val.val:ℤ) < (x r j.1:ℤ) else (x r j.1:ℤ) < (j.2.val.val:ℤ)) := by
    intro r
    simpa only [V,Finset.mem_filter,Finset.mem_univ,true_and] using strictTest_as_int x c j r
  have he : U∩V = signedEvent x (insert (j,b) T) := by
    ext r
    simp only [U,V,signedEvent,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨h₁,h₂⟩ z hz
      obtain rfl | hz := Finset.mem_insert.mp hz
      · exact h₂
      · exact h₁ _ hz
    · intro h
      exact ⟨fun z hz => h z (Finset.mem_insert_of_mem hz), h _ (Finset.mem_insert_self _ _)⟩
  unfold signMass
  simp_rw [Int.cast_natCast, ← hV]
  rw [FiniteLaw.mass_indicator,conditional_mass_scale,he] <;> rfl

theorem hereditary_of_conditional (P : FiniteLaw S) (x : S → Fin m → ℕ)
    (c : Fin m → Fin B) {p δ σ : ℝ} (hp : 0 < p)
    (h : ∀ E : Finset S, ∀ hE : 0 < P.mass E, p ≤ P.mass E →
      ∃ e : Fin m → ℝ, (∀ i, 0 ≤ e i ∧ e i ≤ 10*(B:ℝ)) ∧
        (nL2 e)^2 ≤ δ*σ ∧
        ∀ j : Test m B, e j.1 < |centerVal c j.1-(j.2.val.val:ℝ)| →
          (1:ℝ)/8 ≤ signMass (P.onEvent E hE) (fun r => (x r j.1:ℤ))
            (centerVal c j.1) (j.2.val.val:ℤ)) :
    HereditarySignStable x c P p δ σ := by
  classical
  intro T hT
  have hT' : 0 < P.mass (signedEvent x T) := hp.trans_le hT
  obtain ⟨e,hbounds,he,hsgn⟩ := h (signedEvent x T) hT' hT
  refine ⟨e,hbounds,?_,?_⟩
  · simpa only [nL2_sq,Fintype.card_fin] using he
  · intro j hj
    have hsign := hsgn j hj
    rw [conditioned_sign_mass P x c T j hT'] at hsign
    have hh := (le_div_iff₀ hT').mp hsign
    change P.mass (signedEvent x T)/8 ≤ _
    rwa [show P.mass (signedEvent x T)/8 = (1/8:ℝ)*P.mass (signedEvent x T) by ring]

#print axioms conditioned_sign_mass
#print axioms hereditary_of_conditional
end CriticalEntropy

-- Source module HighMassProof

open scoped BigOperators
namespace CriticalEntropy
open CenterCount

theorem high_mass_from_stability_centers (hSt : VarianceStabilityTarget)
    (hCt : CenterCountingTarget) : HighMassTarget := by
  classical
  obtain ⟨a₀,C₀,ha₀,ha₁,hC₀,hst⟩ := hSt
  have hC₀p : 0 < C₀ := by linarith
  obtain ⟨K₀,K₁,δ₀,hK₀,hK₁,hδ₀,hct⟩ := hCt
  obtain ⟨ρ,j₀,hρ,hρ1,hρδ,hρs,hj₀⟩ := choose_mass_stability_parameters ha₀ ha₁ hC₀ hδ₀
  let L₀ : ℝ := K₀+4
  let L₁ : ℝ := L₀+(j₀:ℝ)*C₀
  let L₂ : ℝ := L₁+2
  let L : ℝ := L₂+K₁+C₀
  refine ⟨L+2,by dsimp [L,L₂,L₁,L₀]; positivity,?_⟩
  intro S _ m B d hm hB hd x hx hdim τ hτ hτ' μ
  by_contra! hSmall
  let X : S → Fin m → ℤ := fun s i => x s i
  let R : ℝ := (d:ℝ)*Real.log (Real.exp 1*(B:ℝ)/τ)
  let J : ℕ := ⌈(B:ℝ)^2/τ⌉₊
  let V := fun P : FiniteLaw S => meanVariance P X
  have hm' : 0 < Fintype.card (Fin m) := by simpa
  have hB' : (2:ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : 0 ≤ (B:ℝ) := by positivity
  have hsc := mass_scale (B:ℝ) τ hB' hτ hτ' d hd
  have heR : Real.exp 1*((B:ℝ)/τ) = Real.exp 1*(B:ℝ)/τ := by ring
  have hsc' : 0 < R ∧ 0 < J ∧ (B:ℝ)^2 ≤ (2:ℝ)^J*τ ∧
      Real.exp (-2*R) ≤ 2*τ ∧ 4*(J:ℝ) ≤ Real.exp (4*R) := by
    dsimp only at hsc
    rw [heR] at hsc
    exact hsc
  obtain ⟨hR,hJ,hpow,hτR,hJR⟩ := hsc'
  obtain ⟨hDrop,hStable⟩ := hst S (Fin m) hm' B d hB hd τ hτ hτ' x hx hdim
  have hFloor (P : FiniteLaw S) (hP : Dominated P μ (Real.exp (L*R))) : 1/4+τ < V P :=
    μ.variance_floor_of_small_ball P
      (fun s => (nL2 (fun i => (X s i:ℝ)-coordinateMean P X i))^2)
      (fun s => sq_nonneg _) hτ hτ' hτR hP (hSmall (coordinateMean P X))
  have hL₀ : L₀ ≤ L := by
    have hh : 0 ≤ (j₀:ℝ)*C₀ := by positivity
    dsimp [L,L₂,L₁]
    linarith
  have hL₁ : L₁ ≤ L := by dsimp [L,L₂]; linarith
  have h4 : 4 ≤ Real.exp (L₀*R) := by
    have hJ' : (1:ℝ) ≤ J := by exact_mod_cast hJ
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (show 4 ≤ L₀ by dsimp [L₀]; linarith) hR.le)
    exact (by linarith : (4:ℝ) ≤ 4*(J:ℝ)).trans (hJR.trans he)
  have hVmax (P : FiniteLaw S) : V P ≤ (B:ℝ)^2 := by
    unfold V meanVariance
    rw [← P.E_const ((B:ℝ)^2)]
    apply P.E_mono
    intro s
    have h := bounded_mean_drift_sq P X (B:ℝ) hB0 (fun i => (X s i:ℝ))
      (fun r i => by positivity) (fun r i => by dsimp [X]; exact_mod_cast hx r i)
      (fun i => by positivity) (fun i => by dsimp [X]; exact_mod_cast hx s i)
    have hs : (fun i => (X s i:ℝ)-coordinateMean P X i) =
        fun i => -(coordinateMean P X i-(X s i:ℝ)) := by funext i; ring
    rw [hs,nL2_sq]
    rw [nL2_sq] at h
    simp_rw [neg_sq]
    exact h
  let ok (U : Finset S) (Q : FiniteLaw S) :=
    (∀ s, 0 < Q.w s → s ∈ U) ∧ Dominated Q μ (Real.exp (L₀*R))
  let F (Q : FiniteLaw S) := V Q-1/4
  have hfeas (U : Finset S) (hU : 1/4 ≤ μ.mass U) : ∃ Q, ok U Q := by
    have hu : 0 < μ.mass U := by linarith
    refine ⟨μ.onEvent U hu, μ.onEvent_support U hu,?_⟩
    intro s
    have hh : (μ.mass U)⁻¹ ≤ 4 := by
      have h := (inv_le_inv₀ hu (by norm_num : (0:ℝ)<1/4)).mpr hU
      norm_num at h ⊢
      exact h
    exact (μ.onEvent_density U hu s).trans
      (mul_le_mul_of_nonneg_right (hh.trans h4) (μ.w_nonneg s))
  have hF (U : Finset S) (Q : FiniteLaw S) (hQ : ok U Q) : τ ≤ F Q ∧ F Q ≤ (B:ℝ)^2 := by
    have hl := hFloor Q (dominated_exp_mono hL₀ hR.le hQ.2)
    have hh := hVmax Q
    dsimp [F]
    constructor <;> linarith
  obtain ⟨v,b,D,U,hb,hv0,hv1,hD,hDB,hU,hUF,hApprox⟩ :=
    stable_law_profile μ ok F J τ ((B:ℝ)^2) hJ hτ hpow hfeas hF
  have hDp : 0 < D := hτ.trans_le hD
  let σ := D/16
  let Small := {U' : Finset S // U' ⊆ U ∧ v-b ≤ μ.mass U'}
  have hloc (U' : Small) :
      ∃ (P : FiniteLaw S) (c : Fin m → Fin B),
        HereditarySignStable x c P (Real.exp (-K₁*R)) δ₀ σ ∧ τ < ρ*D ∧
        ∃ Q : FiniteLaw S, (∀ s, 0 < Q.w s → s ∈ U'.val) ∧
          V Q ≤ 1/4+ρ*D ∧
          nL2 (fun i => coordinateMean Q X i-centerVal c i) ≤ Real.sqrt D/4 := by
    obtain ⟨P,hP,hFP⟩ := hApprox U'.val U'.property.2
    have hhdrop (P : FiniteLaw S) (hF : τ ≤ F P) :
        ∃ Q, Dominated Q P (Real.exp (C₀*R)) ∧ F Q ≤ (1-a₀)*F P := by
      obtain ⟨Q,hQ,hQ'⟩ := hDrop P (F P) hF (by dsimp [F,V]; ring)
      have hQ'' : V Q ≤ 1/4+(1-a₀)*F P := hQ'
      exact ⟨Q,hQ,by change V Q-1/4 ≤ (1-a₀)*F P; linarith only [hQ'']⟩
    obtain ⟨Q,hQ,hQP,hQF⟩ := iterate_variance_drop μ F (3*D) L₀ C₀ (1-a₀) τ R
      (by linarith) hhdrop j₀
      (fun Q hQ => by
        have hh := hFloor Q (dominated_exp_mono hL₁ hR.le hQ)
        dsimp [F]; linarith) (by linarith) hR.le P hP.2 hFP
    have hVQ : V Q ≤ 1/4+ρ*D := by
      have hh := mul_le_mul_of_nonneg_right hj₀ hDp.le
      dsimp [F] at hQF
      nlinarith only [hh,hQF]
    have hρD : τ < ρ*D := by
      have hh := hFloor Q (dominated_exp_mono hL₁ hR.le hQ)
      linarith only [hh,hVQ]
    let u := coordinateMean Q X
    let f := fun s => (nL2 (fun i => (X s i:ℝ)-u i))^2
    let E := Finset.univ.filter (fun s => f s ≤ 1/4+2*(ρ*D))
    have hE := markov_for_condition Q f (fun _ => sq_nonneg _) hτ hτ' hρD.le hτR hVQ
    have hEp : 0 < Q.mass E := (Real.exp_pos _).trans_le hE
    let P' := Q.onEvent E hEp
    have hP' : Dominated P' μ (Real.exp (L₂*R)) := by
      simpa only [L₂,add_comm L₁ 2] using
        dominated_exp_add (event_dom_exp Q E hEp (2*R) (by simpa only [neg_mul] using hE)) hQ
    have hu0 (i : Fin m) : 0 ≤ u i := Q.E_nonneg (fun s => by positivity)
    have hu1 (i : Fin m) : u i ≤ (B:ℝ) := by
      change Q.E (fun s => (X s i:ℝ)) ≤ _
      rw [← Q.E_const (B:ℝ)]
      exact Q.E_mono (fun s => by dsimp [X]; exact_mod_cast hx s i)
    obtain ⟨k,hk⟩ := coordinate_cells (by omega : 0 < B) u hu0 hu1
    let c (i : Fin m) : Fin B := ⟨(k i).toNat,by have := (hk i).2.1; omega⟩
    have hc (i : Fin m) : centerVal c i = (k i:ℝ)+1/2 := by
      have hi : (0:ℤ) ≤ k i := (hk i).1
      have he : ((k i).toNat:ℝ) = (k i:ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg hi)
      change ((k i).toNat:ℝ)+1/2 = (k i:ℝ)+1/2
      rw [he]
    have hK : 0 ≤ K₁ := hK₁.le
    have hD' : τ ≤ 2*(ρ*D) := by linarith
    obtain ⟨huNear,hSign⟩ := hStable u k hk P' (2*(ρ*D)) K₁ hD' hK
      (fun s hs => (Finset.mem_filter.mp (Q.onEvent_support E hEp s hs)).2)
      (fun Q' hQ' => by
        have hh := dominated_exp_add hQ' hP'
        have hh' : Dominated Q' μ (Real.exp (L*R)) := by
          convert hh using 2 <;> dsimp [L] <;> ring
        have hLow : 1/4+τ < meanVariance Q' X := hFloor Q' hh'
        exact (show (1:ℝ)/4 ≤ 1/4+τ by linarith).trans hLow.le)
    refine ⟨P',c,?_,hρD,Q,?_,hVQ,?_⟩
    · apply hereditary_of_conditional P' x c (Real.exp_pos _)
      intro T hT hmass
      have hQ' := event_dom_exp P' T hT (K₁*R) (by simpa only [neg_mul] using hmass)
      obtain ⟨e,heb,hE',ht⟩ := hSign _ hQ'
      refine ⟨e,heb,hE'.trans ?_,?_⟩
      · dsimp [σ]
        nlinarith only [mul_le_mul_of_nonneg_right hρδ hDp.le]
      · intro j hdist
        rw [hc] at hdist ⊢
        exact ht j.1 (j.2.val.val:ℤ) (by have := j.2.property; omega)
          (by exact_mod_cast j.2.val.isLt) hdist
    · exact fun s hs => hP.1 s (hQP.prior_support s hs)
    · have hh : nL2 (fun i => u i-centerVal c i) ^ 2 ≤ (Real.sqrt D/4)^2 := by
        simp_rw [hc]
        have hs := Real.sq_sqrt hDp.le
        have hρs' := pow_le_pow_left₀ (Real.sqrt_nonneg (2*C₀*ρ)) hρs 2
        rw [Real.sq_sqrt (by positivity)] at hρs'
        nlinarith only [huNear,hs,mul_le_mul_of_nonneg_right hρs' hDp.le]
      exact nL2_le_of_sq (by positivity) hh
  have hb0 : 0 < b := by rw [hb]; positivity
  have hU' : U ⊆ U ∧ v-b ≤ μ.mass U := ⟨fun _ h => h,by linarith⟩
  obtain ⟨_,_,_,hσ',_⟩ := hloc ⟨U,hU'⟩
  have hσ : τ ≤ σ := by
    dsimp [σ]
    have h := mul_le_mul_of_nonneg_right hρ1 hDp.le
    linarith only [h,hσ']
  have hσB : σ ≤ (B:ℝ)^2 := by
    dsimp [σ]
    linarith
  choose P c hc hτD Q hQs hQV hQc using hloc
  let Δ (i j : Small) := (nL2 (fun a => centerVal (c i) a-centerVal (c j) a))^2
  have hsym i j : Δ i j = Δ j i := by
    unfold Δ
    rw [nL2_sq,nL2_sq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hdiag i : Δ i i ≤ σ := by
    unfold Δ
    simp [nL2_sq,show 0 ≤ σ by linarith]
  obtain ⟨T,hsep,hmax⟩ := extract_maximal_packing Δ σ hsym hdiag
  have hS : Nonempty S := by
    by_cases h : Nonempty S
    · exact h
    · letI : IsEmpty S := ⟨fun s => h ⟨s⟩⟩
      have hs := μ.w_sum
      simp at hs
  have hTc : (T.card:ℝ) ≤ Real.exp (K₀*R) := by
    have hh := hct hm hB hd hS x hx (fun A _ hA => hdim A hA)
      τ σ hτ hτ' hσ hσB (fun i : T => c i.val) (fun i : T => P i.val)
      (fun i j hij => by
        have h := hsep i.val i.property j.val j.property (fun he => hij (Subtype.ext he))
        simpa only [Δ,nL2_sq,Fintype.card_fin] using h)
      (fun i : T => hc i.val)
    simpa using hh
  let Ball (i : Small) := Finset.univ.filter (fun s =>
    (nL2 (fun a => (X s a:ℝ)-centerVal (c i) a))^2 ≤ 1/4+D/2)
  have hHit (U' : Finset S) (hsub : U' ⊆ U) (hmass : v-b ≤ μ.mass U') :
      ∃ i ∈ T, (U' ∩ Ball i).Nonempty := by
    let i : Small := ⟨U',hsub,hmass⟩
    obtain ⟨j,hj,hij⟩ := hmax i
    have hcy : nL2 (fun a => centerVal (c i) a-centerVal (c j) a) ≤ Real.sqrt D/4 := by
      apply nL2_le_of_sq (by positivity)
      have hs := Real.sq_sqrt hDp.le
      change Δ i j ≤ _
      dsimp [σ] at hij
      nlinarith only [hij,hs]
    have hv := near_center_low_variance (Q i) X (coordinateMean (Q i) X)
      (centerVal (c i)) (centerVal (c j)) hρ1 hDp.le rfl (hQV i) (hQc i) hcy
    obtain ⟨s,hs,hbs⟩ := some_support_inside_ball (Q i) X (centerVal (c j)) (1/4+D/2) hv
    exact ⟨j,hj,s,Finset.mem_inter.mpr ⟨hQs i s hs,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbs⟩⟩⟩
  obtain ⟨i,hi,hmi⟩ := μ.hit_mass_pigeonhole U T Ball v b (Real.exp (K₀*R)) hb0
    (Real.exp_pos _) hU hTc hHit
  have hInv : Real.exp (-(L₀*R)) ≤ b/Real.exp (K₀*R) := by
    have he : b/Real.exp (K₀*R) = (4*(J:ℝ)*Real.exp (K₀*R))⁻¹ := by
      rw [hb]
      field_simp
    rw [he,Real.exp_neg]
    apply (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_right hJR (Real.exp_pos (K₀*R)).le
    rw [← Real.exp_add] at hh
    have hc0 : 4*R+K₀*R = L₀*R := by dsimp [L₀]; ring
    simpa only [hc0] using hh
  have hmi' := hInv.trans hmi
  have hp : 0 < μ.mass (U∩Ball i) := (Real.exp_pos _).trans_le hmi'
  let Q' := μ.onEvent (U∩Ball i) hp
  have hQ' : ok U Q' := ⟨fun s hs =>
    (Finset.mem_inter.mp (μ.onEvent_support _ hp s hs)).1,event_dom_exp μ _ hp (L₀*R) hmi'⟩
  have ha := meanAround_le_of_support Q' X (centerVal (c i)) (1/4+D/2) (fun s hs =>
    (Finset.mem_filter.mp (Finset.mem_inter.mp (μ.onEvent_support _ hp s hs)).2).2)
  rw [meanAround_variance] at ha
  have hF' := hUF Q' hQ'
  dsimp [F,V] at hF'
  nlinarith only [ha,hF',hDp,sq_nonneg (nL2 (fun a => coordinateMean Q' X a-centerVal (c i) a))]

#print axioms high_mass_from_stability_centers
end CriticalEntropy
