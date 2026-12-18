import AbsolutePaper.WidthLOO
import AbsolutePaper.RiskBounds

namespace AbsolutePAC
open scoped BigOperators
variable {F : Type*} [Nonempty F] {m : ℕ}

def endpointLabels (R : ℝ) (s : Fin m→Bool) (i : Fin m) : ℝ := if s i then R else -R

theorem endpoint_optimum_regret_exact (R : ℝ) (v : F→Fin m→ℝ)
    (hf : ∀ f i, v f i ∈ Set.Icc (-R) R)
    (A : (Fin m→ℝ)→Fin m→ℝ) (hA : LeaveOneOut A)
    (hopt : ∀ y, regret v A y ≤ width v) (s : Fin m→Bool) :
    regret v A (endpointLabels R s) = width v := by
  have hignore (i : Fin m) (r : Fin m→Bool) (b : Bool) :
      A (endpointLabels R (Function.update r i b)) i = A (endpointLabels R r) i := by
    have h : endpointLabels R (Function.update r i b) =
        Function.update (endpointLabels R r) i (if b then R else -R) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [endpointLabels]
      · simp [endpointLabels,Function.update_of_ne hj]
    rw [h,hA]
  have hsum : (∑ r : Fin m→Bool, support Finset.univ v r) ≤
      ∑ r : Fin m→Bool, regret v A (endpointLabels R r) :=
    mean_endpoint_regret_lower v hf (fun i r => A (endpointLabels R r) i) hignore
  letI : Nonempty (Fin m→Bool) := ⟨fun _ => false⟩
  have hc : 0 < (Fintype.card (Fin m→Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw : (∑ _r : Fin m→Bool, width v) =
      ∑ r : Fin m→Bool, support Finset.univ v r := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold width
    field_simp
  rw [← hw] at hsum
  have hzero : (∑ r : Fin m→Bool, (width v-regret v A (endpointLabels R r))) = 0 := by
    rw [Finset.sum_sub_distrib]
    exact le_antisymm (sub_nonpos.mpr hsum)
      (sub_nonneg.mpr (Finset.sum_le_sum fun r _ => hopt _))
  have hnonneg : ∀ r ∈ (Finset.univ : Finset (Fin m→Bool)),
      0 ≤ width v-regret v A (endpointLabels R r) :=
    fun r _ => sub_nonneg.mpr (hopt _)
  have hs := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero s (Finset.mem_univ _)
  linarith

theorem average_abs_endpoint {U : Type*} [Fintype U] [Nonempty U]
    (g : U→ℝ) (R : ℝ) (b : Bool) (hb : ∀ u, g u ∈ Set.Icc (-R) R) :
    |(∑ u,g u)/Fintype.card U-(if b then R else -R)| =
      (∑ u,|g u-(if b then R else -R)|)/Fintype.card U := by
  have H := Risk.finite_average_in_Icc hb
  have hc : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  cases b
  · simp only [Bool.false_eq_true,if_false]
    rw [abs_of_nonneg (sub_nonneg.mpr H.1)]
    simp_rw [fun u => abs_of_nonneg (sub_nonneg.mpr (hb u).1)]
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp <;> ring
  · simp only [if_true]
    rw [abs_of_nonpos (sub_nonpos.mpr H.2),neg_sub]
    simp_rw [fun u => abs_of_nonpos (sub_nonpos.mpr (hb u).2),neg_sub]
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp <;> ring

/-- Both explicit learners attain the minimax width at each endpoint labeling. -/
theorem endpoints_attain_width (R : ℝ) (v : F→Fin m→ℝ)
    (hf : ∀ f i, v f i ∈ Set.Icc (-R) R) (s : Fin m→Bool) :
    regret v (averagedPrediction R v) (endpointLabels R s) = width v ∧
      ((∑ i, (∑ u : Seed m, |seededPrediction R v (endpointLabels R s) i u-endpointLabels R s i|)/
        Fintype.card (Seed m)) - empirical Finset.univ v (endpointLabels R s)) = width v := by
  let y := endpointLabels R s
  letI : Nonempty (Seed m) := ⟨(Equiv.refl _,fun _ => false)⟩
  have hdet := endpoint_optimum_regret_exact R v hf (averagedPrediction R v)
    (averagedPrediction_ignores_label R v) (averagedPrediction_regret_upper R v hf) s
  refine ⟨hdet,?_⟩
  have hEq :
      (∑ i, (∑ u : Seed m, |seededPrediction R v y i u-y i|)/Fintype.card (Seed m)) =
      ∑ i, |averagedPrediction R v y i-y i| := by
    apply Finset.sum_congr rfl
    intro i _
    exact (average_abs_endpoint (seededPrediction R v y i) R (s i)
      (fun u => Risk.seededPrediction_bounded v y hf i u)).symm
  change (∑ i, (∑ u : Seed m, |seededPrediction R v y i u-y i|)/Fintype.card (Seed m)) -
    empirical Finset.univ v y = width v
  rw [hEq]
  exact hdet

/-- Predicted and observed labels may both be clipped to the permitted interval. -/
def BoundedLOORule (m : ℕ) (R : ℝ) :=
  {A : (Fin m→ℝ)→Fin m→ℝ // LeaveOneOut A ∧ ∀ y i, A y i ∈ Set.Icc (-R) R}

def BoundedLabels (m : ℕ) (R : ℝ) := {y : Fin m→ℝ // ∀ i, y i ∈ Set.Icc (-R) R}

noncomputable def worstBoundedRegret (v : F→Fin m→ℝ) {R : ℝ} (A : BoundedLOORule m R) : ℝ :=
  ⨆ y : BoundedLabels m R, regret v A.val y.val

theorem bounded_minimax_value (v : F→Fin m→ℝ) {R : ℝ}
    (hR : 0 ≤ R) (hf : ∀ f i, v f i ∈ Set.Icc (-R) R) :
    (⨅ A : BoundedLOORule m R, worstBoundedRegret v A) = width v := by
  letI : Nonempty (BoundedLabels m R) := ⟨⟨fun _ => 0, fun _ => ⟨neg_nonpos.mpr hR,hR⟩⟩⟩
  letI : Nonempty (Seed m) := ⟨(Equiv.refl _,fun _ => false)⟩
  let A₀ : BoundedLOORule m R := ⟨averagedPrediction R v,
    averagedPrediction_ignores_label R v,fun y i =>
      Risk.finite_average_in_Icc (fun u => Risk.seededPrediction_bounded v y hf i u)⟩
  letI : Nonempty (BoundedLOORule m R) := ⟨A₀⟩
  have hb (A : BoundedLOORule m R) :
      BddAbove (Set.range (fun y : BoundedLabels m R => regret v A.val y.val)) := by
    refine ⟨(m:ℝ)*(2*R),?_⟩
    rintro _ ⟨y,rfl⟩
    have hi (i : Fin m) : |A.val y.val i-y.val i| ≤ 2*R := by
      rw [abs_le]
      constructor <;> linarith [(A.property.2 y.val i).1,(A.property.2 y.val i).2,
        (y.property i).1,(y.property i).2]
    have hsum := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin m))) (fun i _ => hi i)
    have hemp : 0 ≤ empirical Finset.univ v y.val := by
      unfold empirical
      exact le_ciInf (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    change (∑ i, |A.val y.val i-y.val i|) - empirical Finset.univ v y.val ≤ (m:ℝ)*(2*R)
    exact (sub_le_self _ hemp).trans hsum
  have hlow (A : BoundedLOORule m R) : width v ≤ worstBoundedRegret v A := by
    obtain ⟨y,hy,h⟩ := (deterministic_minimax v hR hf).2 A.val A.property.1
    exact h.trans (le_ciSup (hb A) ⟨y,hy⟩)
  have hhigh : worstBoundedRegret v A₀ ≤ width v := by
    apply ciSup_le
    intro y
    exact averagedPrediction_regret_upper R v hf y.val
  have hlower : BddBelow (Set.range (fun A : BoundedLOORule m R => worstBoundedRegret v A)) := by
    refine ⟨width v,?_⟩
    rintro _ ⟨A,rfl⟩
    exact hlow A
  exact le_antisymm ((ciInf_le hlower A₀).trans hhigh) (le_ciInf hlow)

end AbsolutePAC

#print axioms AbsolutePAC.endpoints_attain_width

#print axioms AbsolutePAC.bounded_minimax_value
