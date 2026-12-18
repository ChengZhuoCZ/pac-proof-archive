import AbsolutePaper.FreshSplit
import AbsolutePaper.FreshConditional
import AbsolutePaper.SmallerConditional
import AbsolutePaper.ExposureSpace

namespace AbsolutePAC.Risk
open MeasureTheory
variable {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
  {n : ℕ}

def orderedPrefix (t : Fin (n+1)) (z : Fin (n+1) → Z) : Fin t.val → Z :=
  fun j => z (Fin.castLE t.isLt.le j)

def forwardInfo (k : ℕ) : MeasurableSpace (A×(Fin (n+1)→Z)) :=
  exposureInfo Prod.fst Prod.snd (fun i => i.val < k)

theorem forwardInfo_mono : Monotone (forwardInfo (A:=A) (Z:=Z) (n:=n)) :=
  fun _ _ h => exposureInfo_mono Prod.fst Prod.snd (fun _ hi => hi.trans_le h)

theorem forwardInfo_le (k : ℕ) :
    forwardInfo (A:=A) (Z:=Z) (n:=n) k ≤
      (inferInstance : MeasurableSpace (A×(Fin (n+1)→Z))) :=
  exposureInfo_le (aux:=(Prod.fst : A×(Fin (n+1)→Z)→A)) (data:=Prod.snd)
    measurable_fst (fun i => (measurable_pi_apply i).comp measurable_snd) _

theorem orderedPrefix_measurable (t : Fin (n+1)) :
    Measurable[forwardInfo (A:=A) (Z:=Z) t.val]
      (fun w : A×(Fin (n+1)→Z) => (w.1,orderedPrefix t w.2)) := by
  letI : MeasurableSpace (A×(Fin (n+1)→Z)) := forwardInfo t.val
  have ha : Measurable[forwardInfo (A:=A) (Z:=Z) t.val] (Prod.fst : A×(Fin (n+1)→Z)→A) :=
    exposureInfo_measurable_aux Prod.fst Prod.snd _
  have hs (j : Fin t.val) : Measurable[forwardInfo (A:=A) (Z:=Z) t.val]
      (fun w : A×(Fin (n+1)→Z) => orderedPrefix t w.2 j) :=
    exposureInfo_measurable_coord Prod.fst Prod.snd (Fin.castLE t.isLt.le j) j.isLt
  exact ha.prodMk (measurable_pi_lambda _ hs)

theorem forward_current_adapted (t : Fin (n+1))
    (d : (A×(Fin t.val→Z))×Z → ℝ) (hd : Measurable d) :
    Measurable[forwardInfo (A:=A) (Z:=Z) (t.val+1)]
      (fun w : A×(Fin (n+1)→Z) => d ((w.1,orderedPrefix t w.2),w.2 t)) :=
  hd.comp (((orderedPrefix_measurable t).mono (forwardInfo_mono (Nat.le_succ _)) le_rfl).prodMk
    (exposureInfo_measurable_coord Prod.fst Prod.snd t (Nat.lt_succ_self _)))

/-- Forward conditioning for the original learner law (with common side information):
only the new iid datum is integrated, and one may take the σ-field of just the prefix. -/
theorem forward_conditioned_current (Q : Measure A) (P : Measure Z)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (t : Fin (n+1))
    (d : (A×(Fin t.val→Z))×Z → ℝ) (hd : Measurable d) {B : ℝ}
    (hb : ∀ w, ‖d w‖ ≤ B) :
    condExp (forwardInfo (A:=A) (Z:=Z) t.val) (Q.prod (Measure.pi fun _ : Fin (n+1) => P))
      (fun w : A×(Fin (n+1)→Z) => d ((w.1,orderedPrefix t w.2),w.2 t))
      =ᵐ[Q.prod (Measure.pi fun _ : Fin (n+1) => P)]
      (fun w => ∫ z, d ((w.1,orderedPrefix t w.2),z) ∂P) := by
  let e (w : A×(Fin (n+1)→Z)) := ((w.1,fun j => w.2 (t.succAbove j)),w.2 t)
  let a (j : Fin t.val) : Fin n := Fin.castLE (Nat.lt_succ_iff.mp t.isLt) j
  let r (u : A×(Fin n→Z)) := (u.1,fun j => u.2 (a j))
  have he := iid_fresh_split Q P t
  have hr : Measurable r := measurable_fst.prodMk (measurable_pi_lambda _ fun j =>
    (measurable_pi_apply (a j)).comp measurable_snd)
  have hidx (j : Fin t.val) : t.succAbove (a j) = Fin.castLE t.isLt.le j := by
    rw [Fin.succAbove_of_castSucc_lt _ _ j.isLt]
    exact Fin.ext rfl
  have hEq (w : A×(Fin (n+1)→Z)) :
      r (e w).1 = (w.1,orderedPrefix t w.2) := by
    apply Prod.ext
    · rfl
    · funext j
      exact congrArg w.2 (hidx j)
  let D (w : (A×(Fin n→Z))×Z) := d (r w.1,w.2)
  have hD : Measurable D := hd.comp ((hr.comp measurable_fst).prodMk measurable_snd)
  have hi : Integrable D ((Q.prod (Measure.pi fun _ : Fin n => P)).prod P) :=
    (integrable_const B).mono hD.aestronglyMeasurable
      (ae_of_all _ fun w => (hb (r w.1,w.2)).trans (le_abs_self B))
  have heq (w : A×(Fin (n+1)→Z)) : D (e w) = d ((w.1,orderedPrefix t w.2),w.2 t) := by
    change d (r (e w).1,w.2 t) = _
    rw [hEq]
  have hm₂ : MeasurableSpace.comap (Prod.fst ∘ e) (inferInstance : MeasurableSpace (A×(Fin n→Z))) ≤ (inferInstance : MeasurableSpace (A×(Fin (n+1)→Z))) :=
    (measurable_fst.comp he.measurable).comap_le
  have hm₁₂ : forwardInfo (A:=A) (Z:=Z) t.val ≤ MeasurableSpace.comap (Prod.fst ∘ e) (inferInstance : MeasurableSpace (A×(Fin n→Z))) := by
    have hp : Measurable[MeasurableSpace.comap (Prod.fst ∘ e) (inferInstance : MeasurableSpace (A×(Fin n→Z)))] (Prod.fst ∘ e) := comap_measurable _
    refine sup_le (measurable_fst.comp hp).comap_le (iSup_le fun i => ?_)
    have hi' : t.succAbove (i.val.castPred (Fin.ne_of_lt (Nat.lt_of_lt_of_le i.property t.le_last))) = i.val :=
      Fin.succAbove_castPred_of_lt t i.val i.property
    have hh := ((measurable_pi_apply (i.val.castPred
      (Fin.ne_of_lt (Nat.lt_of_lt_of_le i.property t.le_last)))).comp measurable_snd).comp hp
    have hh' : Measurable[MeasurableSpace.comap (Prod.fst ∘ e) (inferInstance : MeasurableSpace (A×(Fin n→Z)))] (fun w : A×(Fin (n+1)→Z) => w.2 i.val) := by
      simpa [Function.comp_def,e,hi'] using hh
    exact hh'.comap_le
  have hMu : StronglyMeasurable[forwardInfo (A:=A) (Z:=Z) t.val]
      (fun w : A×(Fin (n+1)→Z) => ∫ z, d ((w.1,orderedPrefix t w.2),z) ∂P) :=
    hd.stronglyMeasurable.integral_prod_right'.comp_measurable (orderedPrefix_measurable t)
  have hG := condExp_fresh_coord he D hD.stronglyMeasurable hi
  have hfun : D ∘ e = fun w => d ((w.1,orderedPrefix t w.2),w.2 t) :=
    funext heq
  have hpop : (fun w : A×(Fin (n+1)→Z) => ∫ z, D ((e w).1,z) ∂P) =
      fun w => ∫ z, d ((w.1,orderedPrefix t w.2),z) ∂P := by
    funext w
    apply integral_congr_ae
    exact ae_of_all _ fun z => by change d (r (e w).1,z) = _; rw [hEq]
  rw [hfun,hpop] at hG
  have hI : Integrable (fun w => ∫ z, d ((w.1,orderedPrefix t w.2),z) ∂P)
      (Q.prod (Measure.pi fun _ : Fin (n+1) => P)) :=
    integrable_condExp.congr hG
  exact condExp_tower_identify hm₁₂ hm₂ hG hI hMu

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.forward_conditioned_current
