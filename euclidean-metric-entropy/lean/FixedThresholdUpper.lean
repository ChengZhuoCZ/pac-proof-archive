import GridMeasure

open MeasureTheory
namespace CriticalEntropy

private theorem choose_cell {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ∃ j : Fin m, (((j:ℕ):ℝ)/(m:ℝ)) ≤ t ∧ t ≤ ((j:ℕ)+1:ℝ)/(m:ℝ) := by
  by_cases ht0 : 0 < t
  · let x : IntervalPoint := ⟨t, ht0, ht.2⟩
    let j := gridIndex hm x
    have hx : x ∈ gridCell j := gridIndex_mem hm x
    exact ⟨j,hx.1.le,hx.2⟩
  · have ht' : t = 0 := le_antisymm (le_of_not_gt ht0) ht.1
    subst t
    refine ⟨⟨0,hm⟩, ?_, ?_⟩ <;> norm_num

private noncomputable def sparseCenter {d m : ℕ} (hm : 0 < m) (s : Fin d → Fin m)
    (p : ThresholdDomain d) : ℝ :=
  if gridIndex hm p.2 < s p.1 then 1/2
  else if gridIndex hm p.2 = s p.1 then 0 else -1/2

private theorem sparseCenter_measurable {d m : ℕ} (hm : 0 < m) (s : Fin d → Fin m) :
    Measurable (sparseCenter hm s) := by
  let F (p : Fin d × Fin m) : ℝ :=
    if p.2 < s p.1 then 1/2 else if p.2 = s p.1 then 0 else -1/2
  exact (measurable_of_finite F).comp
    (measurable_fst.prodMk ((gridIndex_measurable hm).comp measurable_snd))

private theorem sparseCenter_bounded {d m : ℕ} (hm : 0 < m) (s : Fin d → Fin m)
    (p : ThresholdDomain d) : |sparseCenter hm s p| ≤ 1/2 := by
  unfold sparseCenter
  split
  · norm_num [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  · split <;> norm_num [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]

private noncomputable def sparseCenterL2 {d m : ℕ} (hm : 0 < m) (s : Fin d → Fin m) :
    BlockL2Center d := by
  refine ⟨sparseCenter hm s, fun i => ?_⟩
  have hmF : Measurable (fun x : IntervalPoint => sparseCenter hm s (i,x)) :=
    (sparseCenter_measurable hm s).comp (measurable_const.prodMk measurable_id)
  refine ⟨?_,?_⟩
  · apply (integrable_const (1:ℝ)).mono' hmF.aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs]
    linarith [sparseCenter_bounded hm s (i,x)]
  · apply (integrable_const (1:ℝ)).mono' (hmF.pow_const 2).aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have H := sparseCenter_bounded hm s (i,x)
    have h₁ := (abs_le.mp H).1
    have h₂ := (abs_le.mp H).2
    nlinarith [mul_nonneg (show 0 ≤ 1/2+sparseCenter hm s (i,x) by linarith) (sub_nonneg.mpr h₂)]

theorem fixed_threshold_upper {d : ℕ} (hd : 0 < d) {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) :
    ∃ z : Fin (⌈ε⁻¹⌉₊^d) → BlockL2Center d, ∀ f ∈ thresholdClass d, ∃ j,
      blockL2Sq f (z j) < (1/2+ε)^2 := by
  classical
  let m := ⌈ε⁻¹⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (inv_pos.mpr he)
  have hmr : 0 < (m:ℝ) := by exact_mod_cast hm
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  let e : (Fin d → Fin m) ≃ Fin (m^d) := Fintype.equivOfCardEq (by simp [Fintype.card_fun])
  refine ⟨fun j => sparseCenterL2 hm (e.symm j), fun f hf => ?_⟩
  obtain ⟨t,ht,hft⟩ := hf.2.2
  choose s hs using fun i => choose_cell hm (ht i)
  refine ⟨e s, ?_⟩
  change blockL2Sq f (sparseCenterL2 hm (e.symm (e s))) < (1/2+ε)^2
  rw [Equiv.symm_apply_apply]
  have term (i : Fin d) :
      (∫ x, (f (i,x) - sparseCenter hm s (i,x))^2 ∂intervalLaw) ≤
        1/4 + 3/(4*(m:ℝ)) := by
    let F (x : IntervalPoint) := (f (i,x)-sparseCenter hm s (i,x))^2
    let support := gridCell (s i)
    let G (x : IntervalPoint) := 1/4 + (3/4:ℝ) * support.indicator (fun _ => (1:ℝ)) x
    have hsM : MeasurableSet support := measurable_subtype_coe measurableSet_Ioc
    have hG : Integrable G intervalLaw := (integrable_const _).add
      (((integrable_const (1:ℝ)).indicator hsM).const_mul _)
    have hFbound (x : IntervalPoint) : F x ≤ G x := by
      let j := gridIndex hm x
      have H := gridIndex_mem hm x
      have Fv := (hf.2.1 (i,x)).1
      have hleft (hlt : j < s i) : 0 < f (i,x) := by
        apply (hft (i,x)).2
        have hj : (x:ℝ) ≤ ((j:ℕ)+1:ℝ)/(m:ℝ) := H.2
        have hc : ((j:ℕ)+1:ℝ) ≤ (s i:ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        exact hj.trans ((div_le_div_of_nonneg_right hc hmr.le).trans (hs i).1)
      have hright (hlt : s i < j) : f (i,x) ≤ 0 := by
        apply le_of_not_gt
        intro hh
        have hj : ((j:ℕ):ℝ)/(m:ℝ) < (x:ℝ) := H.1
        have hc : ((s i:ℕ)+1:ℝ) ≤ (j:ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        exact (not_lt_of_ge ((hft (i,x)).1 hh))
          ((hs i).2.trans_lt ((div_le_div_of_nonneg_right hc hmr.le).trans_lt hj))
      have HE : x ∈ support ↔ j = s i := (gridIndex_eq_iff hm x (s i)).symm
      rcases lt_trichotomy j (s i) with h|h|h
      · have hn : x ∉ support := fun hx => (ne_of_lt h) (HE.mp hx)
        have Hf := hleft h
        simp [F,G,sparseCenter,show gridIndex hm x < s i from h,hn]
        have HH := mul_nonneg Hf.le (sub_nonneg.mpr Fv.2.le)
        nlinarith
      · have hp : x ∈ support := HE.mpr h
        simp [F,G,sparseCenter,show gridIndex hm x = s i from h,hp]
        have HH := mul_nonneg (show 0 ≤ 1+f (i,x) by linarith [Fv.1])
          (sub_nonneg.mpr Fv.2.le)
        nlinarith
      · have hn : x ∉ support := fun hx => (ne_of_gt h) (HE.mp hx)
        have Hf := hright h
        simp [F,G,sparseCenter,show ¬ gridIndex hm x < s i from not_lt_of_ge h.le,
          show gridIndex hm x ≠ s i from ne_of_gt h,hn]
        have HH := mul_nonneg (show 0 ≤ 1+f (i,x) by linarith [Fv.1]) (neg_nonneg.mpr Hf)
        nlinarith
    have hFm : Measurable F := by
      unfold F
      exact (((hf.1.comp (measurable_const.prodMk measurable_id)).sub
        ((sparseCenter_measurable hm s).comp (measurable_const.prodMk measurable_id))).pow_const 2)
    have hF : Integrable F intervalLaw := hG.mono' hFm.aestronglyMeasurable (by
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hFbound x)
    change (∫ x, F x ∂intervalLaw) ≤ _
    apply (integral_mono hF hG hFbound).trans
    have heq : (∫ x, G x ∂intervalLaw) = 1/4+3/(4*(m:ℝ)) := by
      have hg1 : Integrable (fun x : IntervalPoint => (3/4:ℝ)*support.indicator (fun _ => (1:ℝ)) x) intervalLaw :=
        ((integrable_const (1:ℝ)).indicator hsM).const_mul (3/4)
      have eG : (∫ x, G x ∂intervalLaw) = (∫ _ : IntervalPoint, (1/4:ℝ) ∂intervalLaw) +
          ∫ x, (3/4:ℝ)*support.indicator (fun _ => (1:ℝ)) x ∂intervalLaw :=
        integral_add (integrable_const (1/4:ℝ)) hg1
      rw [eG, integral_const, integral_const_mul, integral_indicator hsM, integral_const, smul_eq_mul,
        smul_eq_mul]
      change intervalLaw.real Set.univ * (1/4:ℝ) + 3/4 *
        ((intervalLaw.restrict (gridCell (s i))).real Set.univ * 1) = _
      rw [gridCell_mass]
      have Hl : intervalLaw.real Set.univ = 1 := by
        rw [measureReal_def, law_apply MeasurableSet.univ, Set.image_univ, Subtype.range_coe, Real.volume_Ioc]
        norm_num
      rw [Hl]
      ring
    exact heq.le
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) (fun i _ => term i)
  have hmInv : 1/(m:ℝ) ≤ ε := by
    apply (div_le_iff₀ hmr).2
    have hceil := Nat.le_ceil ε⁻¹
    have hp := mul_le_mul_of_nonneg_right hceil he.le
    rw [inv_mul_cancel₀ he.ne'] at hp
    simpa [m,mul_comm] using hp
  unfold blockL2Sq
  apply (div_lt_iff₀ hdR).2
  apply H.trans_lt
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm ((d:ℝ))]
  apply mul_lt_mul_of_pos_right _ hdR
  have Hrewrite : 3/(4*(m:ℝ)) = (3/4)*(1/(m:ℝ)) := by ring
  rw [Hrewrite]
  nlinarith

#print axioms fixed_threshold_upper
end CriticalEntropy
