import CenterSampleBase

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

/-- The original hereditary center-counting proposition, with absolute
K₀, K₁ and δ₀ and the unchanged separation and sign hypotheses. -/
theorem center_counting : CenterCountingTarget := by
  classical
  obtain ⟨param⟩ := split_constants_exist
  obtain ⟨Cq,hCq,hChooseQ⟩ := exists_potential_tail_cutoff
  obtain ⟨C,hC,hSample⟩ := sampled_coordinate_table param.δ param.hδ
  let Cpat := param.Cs + param.Cs*(Cq+1)*Real.log (4/3)+3
  have hCpat : 0 < Cpat := by
    have hCs : 0 ≤ param.Cs := by linarith [param.hCs]
    have hq : 0 ≤ Cq+1 := by positivity
    have hlog : 0 ≤ Real.log (4/3) := Real.log_nonneg (by norm_num)
    unfold Cpat
    positivity
  obtain ⟨K₀,K₁,A,D,hK₀,hK₁,hA,hD,hLogDim,hOuter⟩ :=
    choose_outer_parameters param.hα param.hCh param.hCs hC hCpat 32
  refine ⟨K₀,K₁,param.δ/8,by linarith, hK₁,div_pos param.hδ (by norm_num),?_⟩
  intro m B d hm hB hd Row I _ _ hRow x hBounds hDim τ σ hτ hτ' hτσ hσBound
  dsimp only
  intro c P hSep hStable
  let u := Real.exp 1*(B : ℝ)/τ
  let L := Real.log u
  let R := (d : ℝ)*L
  let M := ⌈Real.exp (K₀*R)⌉₊
  let k := ⌈param.Ch*Real.log (M : ℝ)⌉₊
  have hBp : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hB₁ : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hτ₁ : τ ≤ 1 := by linarith
  have hσ : 0 < σ := hτ.trans_le hτσ
  have hu : 0 < u := by dsimp [u]; positivity
  have hL : 1 ≤ L := by
    unfold L u
    have hh := mul_le_mul_of_nonneg_left (hτ₁.trans hB₁) (Real.exp_nonneg 1)
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp _).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ hτ).mpr hh)
  obtain ⟨hM₂,hM,hk,hsk,hLogM,hkBudget,hkUpper,hCut,hStrict⟩ := hOuter L d hL hd
  change Real.exp (-K₁*R) ≤ ((8 : ℝ)^(2*k))⁻¹ at hCut
  change (k : ℝ) ≤ A*K₀*R at hkUpper
  change 32 ≤ M at hM
  change 3 ≤ k at hk
  have hk₁ : 1 ≤ k := (by decide : 1 ≤ 3).trans hk
  have hExp : Real.exp (K₀*R) ≤ (M : ℝ) := Nat.le_ceil _
  change (Fintype.card I : ℝ) ≤ Real.exp (K₀*R)
  apply Classical.byContradiction
  intro hNot
  have hTooMany := lt_of_not_ge hNot
  obtain ⟨J,hJ⟩ := ceiling_subfamily (Real.exp (K₀*R)) hTooMany
  have hCard : Fintype.card J = M := (Fintype.card_coe J).trans hJ
  have hI' : 0 < Fintype.card J := by rw [hCard]; exact (by decide : 0 < 32).trans_le hM
  let cj : J → Fin m → Fin B := fun h => c h.val
  let Pj : J → FiniteLaw Row := fun h => P h.val
  have hSepj (i j : J) (hij : i ≠ j) :
      σ < (∑ a, (centerVal (cj i) a-centerVal (cj j) a)^2)/(m : ℝ) :=
    hSep i.val j.val (fun he => hij (Subtype.ext he))
  have hProfiles (h : J) := choose_profiles_on_events x (cj h) (Pj h)
    (Real.exp (-K₁*R)) (param.δ/8) σ (hStable h.val)
  choose e he using hProfiles
  have heSample (h : J) (T : Finset (Test m B × Bool)) :
      let E := signedEvent x T
      ((8 : ℝ)^(2*k))⁻¹ ≤ weightMass (Pj h) E →
      (∀ a, 0 ≤ e h E a ∧ e h E a ≤ 10*(B : ℝ)) ∧
        (∑ a, (e h E a)^2)/(m : ℝ) ≤ param.δ/8*σ := by
    dsimp only
    intro hmass
    have hh := he h (signedEvent x T) ⟨T,rfl⟩ (hCut.trans hmass)
    exact ⟨hh.1,hh.2.1⟩
  have hLogJ : Real.log (Fintype.card J : ℝ) ≤ (k : ℝ) := by rw [hCard]; exact hLogM
  obtain ⟨table,hTable⟩ := hSample hm hB hk₁ τ σ hτ hτ₁ hτσ hI' hLogJ x cj Pj e hSepj heSample
  let N := ⌈C*u^4*k⌉₊
  let xt : Row → Fin N → ℕ := fun r => x r ∘ table
  let ct : J → Fin N → Fin B := fun h => cj h ∘ table
  let n := Fintype.card (Test N B)
  have hProfileT (h : J) (S : Finset (Test N B × Bool)) (hS : S.card ≤ 2*k) :
      let E := signedEvent xt S
      ((8 : ℝ)^(2*k))⁻¹ ≤ weightMass (Pj h) E →
        ∃ e', IsErrorProfile xt (ct h) (Pj h) E param.δ σ e' := by
    dsimp only
    intro hmass
    exact ⟨_, table_error_profiles table x cj Pj e k (param.δ/8) param.δ σ
      (Real.exp (-K₁*R)) hTable hCut he h S hS hmass⟩
  obtain ⟨hBu,hu₁,hkN,hNup,hNlow,_⟩ := sampled_exact_size hC hB₁ hτ hτ₁ hτσ hk₁
  change k ≤ N at hkN
  change (N : ℝ) ≤ 2*C*u^4*k at hNup
  obtain ⟨hNn,hnB⟩ := table_test_card_bounds (N := N) hB
  have hkn : k ≤ n := hkN.trans hNn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdk : d ≤ k := by
    exact_mod_cast ((show (d : ℝ) ≤ param.Cs*d by
      simpa using mul_le_mul_of_nonneg_right param.hCs hd'.le).trans hsk)
  have hdn : d ≤ n := hdk.trans hkn
  have hdn' : (d : ℝ) ≤ n := by exact_mod_cast hdn
  let L' := Real.log (Real.exp 1*(n : ℝ)/d)
  have hL' : 1 ≤ L' := by
    unfold L'
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp _).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos 1)
        ((le_div_iff₀ hd').mpr (mul_le_mul_of_nonneg_left hdn' (Real.exp_nonneg 1)))
  let q := ⌈Cq*L'⌉₊
  obtain ⟨hq,hqBound,hqCut⟩ := hChooseQ L' hL'
  have hLExp : Real.exp L' = Real.exp 1*(n : ℝ)/d := by
    have hn : (0 : ℝ) < n := hd'.trans_le hdn'
    exact Real.exp_log (by positivity)
  rw [hLExp] at hqCut
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from (by decide : 0 < 1).trans_le (hk₁.trans hkN))
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from (by decide : 0 < 1).trans_le hk₁)
  have hkUpper' : (k : ℝ) ≤ A*K₀*d*Real.log u := by
    convert hkUpper using 1 <;> (dsimp [R,L]; ring)
  have hND := hLogDim u B K₀ d N k hu hL hBp hBu hK₀ hd' hNp hkp hNup hkUpper'
  have hL'D : L' ≤ D*(L+Real.log K₀) := by
    refine le_trans ?_ hND
    unfold L'
    have hn : (0 : ℝ) < n := hd'.trans_le hdn'
    have hnr : (n : ℝ) ≤ (N : ℝ)*B := by exact_mod_cast hnB
    apply Real.log_le_log (by positivity)
    simpa [mul_assoc] using div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnr (Real.exp_nonneg 1)) hd'.le
  have hContr : Cpat*(d : ℝ)*L' < param.α*K₀*R := by
    have h₁ := mul_le_mul_of_nonneg_left hL'D hCpat.le
    have h₂ := mul_lt_mul_of_pos_right (h₁.trans_lt hStrict) hd'
    dsimp only [R]
    exact (by convert h₂ using 1 <;> ring)
  exact center_contradiction_on_table xt Pj ct param (Cq+1) (by positivity)
    M k q d n hM hCard (fun r i => hBounds r (table i))
    (table_strict_dimension x table B d hDim) (by simp [n]) hq hd hdn hkn hk hkBudget hsk hqBound
    hqCut σ K₀ R hσ (fun i j hij => (hTable.1 i j hij).le)
    hProfileT hExp hContr

end CenterCount
#print axioms CenterCount.center_counting
