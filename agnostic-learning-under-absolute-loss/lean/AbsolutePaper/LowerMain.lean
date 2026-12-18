import AbsolutePaper.HardPACLower
import AbsolutePaper.LowerInterface
import AbsolutePaper.LowerArithmetic

open scoped BigOperators
set_option maxHeartbeats 400000
open MeasureTheory
namespace AbsolutePAC.Lower

noncomputable local instance lowerMainDecEq {I : Type*} : DecidableEq I := Classical.decEq I

/-- The source theorem uses all input distributions with deterministic labels;
for the lower bound it suffices to assume its special case of uniform input. -/
theorem deterministic_label_sample_complexity_lower {d n : ℕ} {R γ ε δ : ℝ}
    (hd : 0 < d) (hγ : 0 < γ) (hγR : γ ≤ R) (he : 0 < ε) (heR : ε ≤ R/24)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/16)
    (hLearner : ∀ (I : Type) [Fintype I] [Nonempty I] (F : Set (I → ℝ)),
      F.Finite → (∀ f ∈ F, ∀ i, f i ∈ Set.Icc (-R) R) →
      ExactFiniteFatDimension F γ d → HasUniformDeterministicPAC F n R (γ/2) ε δ) :
    (1/32768:ℝ)*(R^2/ε^2)*((d:ℝ)+Real.log (1/δ)) ≤ n := by
  classical
  let a := γ/2
  let w := max 0 (a-ε)
  let b := R-w
  have hR : 0 < R := hγ.trans_le hγR
  have hw : 0 ≤ w := le_max_left _ _
  have hwa : w < a := max_lt (by dsimp [a]; linarith) (by linarith)
  have hbw : b+w=R := by dsimp [b]; ring
  have hb : R/2 ≤ b := by
    have hwm : w ≤ R/2 := max_le (by linarith) (by dsimp [a]; linarith)
    dsimp [b]
    linarith
  have ha : a-w ≤ ε := by linarith [le_max_right 0 (a-ε)]
  let β := 12*ε/R
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβ' : β ≤ 1 := (div_le_iff₀ hR).2 (by linarith)
  obtain ⟨m,hm⟩ := exists_nat_ge (max 1 (max (8*R*n/ε) (16*R^2/(δ*ε^2))))
  have hm₁ : (1:ℝ) ≤ m := (le_max_left _ _).trans hm
  have hm0 : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  let I := Fin d × Fin m
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nonempty (Fin m) := ⟨⟨0,hm0⟩⟩
  have mD : (m:ℝ) ≤ Fintype.card I := by
    dsimp [I]
    rw [Fintype.card_prod]
    simp only [Fintype.card_fin, Nat.cast_mul]
    have hdd : (1:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [mul_nonneg (sub_nonneg.mpr hdd) (show 0 ≤ (m:ℝ) by positivity)]
  have hD : 0 < (Fintype.card I:ℝ) := by linarith
  have hobs : 4*R*n/(Fintype.card I:ℝ) ≤ ε/2 := by
    have H : 8*R*n/ε ≤ (Fintype.card I:ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans (hm.trans mD))
    have HH := (div_le_iff₀ he).mp H
    apply (div_le_iff₀ hD).2
    nlinarith only [HH]
  have hvar : 16*R^2/((Fintype.card I:ℝ)*ε^2) ≤ δ := by
    have H : 16*R^2/(δ*ε^2) ≤ (Fintype.card I:ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans (hm.trans mD))
    have HH := (div_le_iff₀ (by positivity : 0 < δ*ε^2)).mp H
    apply (div_le_iff₀ (by positivity : 0 < (Fintype.card I:ℝ)*ε^2)).2
    nlinarith only [HH]
  let F := HardFamily (Fin d) (Fin m) b w
  obtain ⟨Ω,ms,μ,inst,L,hmeas,hPAC⟩ := hLearner I F hardFamily_finite
    (fun f => hardFamily_bounded (show 0 ≤ b by linarith) hw hbw)
    (hardFamily_exact hm0 (by linarith) hw hbw hwa (by linarith))
  letI := ms
  letI := inst
  letI : Fintype (SampleData I n) := by unfold SampleData; infer_instance
  obtain ⟨q,L',hq,hq1,hE⟩ :=
    finite_seed_reduction (Ω:=Ω) (D:=SampleData I n) (T:=I → Bool) (V:=I → ℝ)
      μ L (GoodAgainst F R a ε) hmeas
  let S := SampleData I n × (I → Bool) → Bool
  letI : DecidableEq (SampleData I n × (I → Bool)) := Classical.decEq _
  letI : Fintype S := inferInstanceAs (Fintype ((SampleData I n × (I → Bool)) → Bool))
  let P : Weights S := ⟨q,hq,by
    convert hq1 using 1
    refine Finset.sum_congr (by ext; simp) (fun _ _ => rfl)⟩
  have hPAC' (s : I → Bool) : 1-δ ≤ (P.prod (uniformWeights (Fin n → I))).expect
      (fun z => indicatorBool (HardGood R b w a ε (L' z.1 (labelSample s z.2)) s)) := by
    rw [Weights.prod_expect, P.compose_comm]
    have h_eq (x : Fin n → I) : P.expect (fun i => indicatorBool (HardGood R b w a ε (L' i (labelSample s x)) s)) =
        μ.real {ω | GoodAgainst F R a ε (L ω (labelSample s x)) s = true} := by
      have htest := hE (labelSample s x) s
      rw [← htest]
      unfold Weights.expect P
      refine Finset.sum_congr (by ext; simp) ?_
      intro p _
      congr 1
      let h := L' p (labelSample s x)
      change (if HardGood R b w a ε h s then (1:ℝ) else 0) =
        (if GoodAgainst F R a ε h s = true then 1 else 0)
      have hh : GoodAgainst F R a ε h s = true ↔ HardGood R b w a ε h s :=
        GoodAgainst_hard h s
      by_cases hp : HardGood R b w a ε h s
      · rw [if_pos hp, if_pos (hh.mpr hp)]
      · rw [if_neg hp, if_neg (fun H => hp (hh.mp H))]
    simp_rw [h_eq]
    exact hPAC s
  exact hardPAC_lower hd hm0 P hR hb hw hbw ha he heR hδ hδ' hobs hvar L' hPAC'

#print axioms deterministic_label_sample_complexity_lower
end AbsolutePAC.Lower
