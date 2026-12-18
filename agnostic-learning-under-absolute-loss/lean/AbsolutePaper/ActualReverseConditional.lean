import AbsolutePaper.ReverseInfo
import AbsolutePaper.BankLaws
import AbsolutePaper.ReversePullback
import AbsolutePaper.ReverseProductSplit
import AbsolutePaper.RiskBounds

namespace AbsolutePAC.Risk
open MeasureTheory
attribute [local irreducible] prefixSeedPrediction
variable {F X : Type*} [Nonempty F] [MeasurableSpace X] {n : ℕ}
  [MeasurableSpace (Fin (n+1))] [MeasurableSingletonClass (Fin (n+1))]
  [MeasurableSpace (Equiv.Perm (Fin (n+1)))]
  [MeasurableSingletonClass (Equiv.Perm (Fin (n+1)))]
  [∀ t : Fin (n+1), MeasurableSpace (Seed (t.val+1))]
  [∀ t : Fin (n+1), MeasurableSingletonClass (Seed (t.val+1))]
  [∀ t : Fin (n+1), Nonempty (Seed (t.val+1))]

theorem actual_reverse_conditional (P : Measure (X×ℝ)) [IsProbabilityMeasure P]
    (f : F→X→ℝ) (hm : ∀ k, Measurable (empiricalData (m:=k) f))
    {R a : ℝ} (ha : 0 < a) (hf : ∀ θ x, f θ x ∈ Set.Icc (-R) R)
    (d : ℕ) (hfat : ∀ xs : Fin (d+1) → X, ¬ Threshold.ListFatShatters f xs a)
    (g : F) (hg : Measurable (f g)) (t : Fin (n+1)) :
    ∀ᵐ ω ∂(bankSampleLaw (n:=n) P),
      (condExp (reverseInfo (N:=n+1) (X:=X) (n-t.val)) (bankSampleLaw (n:=n) P)
        (fun w : BankSample (n+1) X => bankLossDifference f R g w.1.1 w.1.2 w.2 t)) ω ≤
      a+max (R-a) 0*(Partial.chainConstant*Real.sqrt (((t.val+1:ℕ):ℝ)*d))/(t.val+1:ℕ) := by
  classical
  let I := Equiv.Perm (Fin (n+1))
  let Z := Fin (n+1) → X×ℝ
  let V (i : Fin (n+1)) := Finset (Fin (n+1)) → Seed (i.val+1)
  let Aux := Z × (∀ j : Fin n,V (t.succAbove j))
  let e (p : BankSample (n+1) X) : (Aux×I)×V t :=
    (((p.2,fun j => p.1.2 (t.succAbove j)),p.1.1),p.1.2 t)
  let Q := (Measure.pi fun _ : Fin (n+1) => P).prod
    (Measure.pi fun j : Fin n => bankRowLaw (t.succAbove j))
  letI : IsProbabilityMeasure Q := by dsimp [Q,bankRowLaw]; infer_instance
  letI (i : Fin (n+1)) : IsProbabilityMeasure (bankRowLaw i) := by unfold bankRowLaw; infer_instance
  let M := (Q.prod (uniformFinite I)).prod (bankRowLaw t)
  let μ := bankSampleLaw (n:=n) P
  have he : MeasurePreserving e μ M :=
    reverse_isolate_row (uniformFinite I) (Measure.pi fun _ : Fin (n+1) => P) bankRowLaw t
  let s := suffixPositions (N:=n+1) (t.val+1)
  let O (p : (Aux×I)×V t) := (p.1.1,suffixObservation s p.1.2)
  let D (p : (Aux×I)×V t) := bankRowLoss f R g p.1.1.1 t p.1.2 p.2
  have hD : Measurable D := by
    let d' (p : (I×V t)×Z) := bankRowLoss f R g p.2 t p.1.1 p.1.2
    have hd' : Measurable d' :=
      measurable_finite_side d' (fun x => measurable_bankRowLoss_W f hm g hg t x.1 x.2)
    have hproj : Measurable (fun p : (Aux×I)×V t => ((p.1.2,p.2),p.1.1.1)) :=
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_fst.comp (measurable_fst.comp measurable_fst))
    exact hd'.comp hproj
  have hB : ∀ p, ‖D p‖ ≤ 2*R := by
    intro p
    have h := absolute_loss_difference_bound (y:=(p.1.1.1 (p.1.2 t)).2)
      (prefixSeedPrediction_bounded f hf (p.2 (prefixSet p.1.2 t.val))
        (sortedTraining p.1.2 p.1.1.1 t) (p.1.1.1 (p.1.2 t)).1) (hf g (p.1.1.1 (p.1.2 t)).1)
    change -(2*R) ≤ D p ∧ D p ≤ 2*R at h
    exact (abs_le.mpr h)
  have hSmall : reverseInfo (N:=n+1) (X:=X) (n-t.val) ≤
      MeasurableSpace.comap (O ∘ e) inferInstance := by
    have hObs : Measurable[MeasurableSpace.comap (O ∘ e) inferInstance] (O ∘ e) :=
      comap_measurable _
    apply sup_le
    · exact (measurable_fst.comp (measurable_fst.comp hObs)).comap_le
    · apply iSup_le
      intro i
      have hi : t < i.val := by
        have hi₀ : n+1-(n-t.val) ≤ i.val.val := i.property
        omega
      let is : {i // i ∈ s} := ⟨i.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
      have hπ := (measurable_pi_apply is).comp (measurable_snd.comp hObs)
      let j := i.val.pred (Fin.ne_of_gt (Fin.lt_of_le_of_lt t.zero_le hi))
      have hp : Measurable[MeasurableSpace.comap (O ∘ e) inferInstance]
          (fun w : BankSample (n+1) X => w.1.2 (t.succAbove j)) :=
        (measurable_pi_apply j).comp (measurable_snd.comp (measurable_fst.comp hObs))
      have htransfer (k : Fin (n+1)) (hk : t.succAbove j = k) :
          Measurable[MeasurableSpace.comap (O ∘ e) inferInstance]
            (fun w : BankSample (n+1) X => w.1.2 k) := by
        subst k
        exact hp
      have hrow := htransfer i.val (Fin.succAbove_pred_of_lt _ _ hi)
      exact (hπ.prodMk hrow).comap_le
  have hmean := condExp_reverse_pullback_upper Q (bankRowLaw t) e he (suffixObservation s)
    D hD hB hSmall (fun w => bank_reverse_mean_bound f ha hf d hfat g w.2 t w.1.1)
  have hDe : D ∘ e = (fun w : BankSample (n+1) X =>
      bankLossDifference f R g w.1.1 w.1.2 w.2 t) := by
    funext w
    rfl
  rw [hDe] at hmean
  exact hmean

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.actual_reverse_conditional
