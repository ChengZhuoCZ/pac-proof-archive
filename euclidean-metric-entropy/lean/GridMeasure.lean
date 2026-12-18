import GridSteps
import JensenSquare
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory
namespace CriticalEntropy

noncomputable def intervalLaw : Measure IntervalPoint :=
  volume.comap (Subtype.val : IntervalPoint → ℝ)

theorem law_apply {s : Set IntervalPoint} (hs : MeasurableSet s) :
    intervalLaw s = volume (Subtype.val '' s) :=
  Measure.comap_apply _ Subtype.val_injective
    (fun t ht => (MeasurableEmbedding.subtype_coe measurableSet_Ioc).measurableSet_image.mpr ht)
    _ hs

instance : IsFiniteMeasure intervalLaw := by
  constructor
  rw [law_apply MeasurableSet.univ, Set.image_univ, Subtype.range_coe, Real.volume_Ioc]
  norm_num

theorem gridCell_mass {m : ℕ} (j : Fin m) :
    (intervalLaw.restrict (gridCell j)).real Set.univ = 1/(m:ℝ) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have h0 : (0:ℝ) ≤ ((j:ℕ):ℝ)/(m:ℝ) := by positivity
  have h1 : ((j:ℕ)+1:ℝ)/(m:ℝ) ≤ 1 := (div_le_one hm).2 (by exact_mod_cast j.isLt)
  have H : Subtype.val '' gridCell j =
      Set.Ioc (((j:ℕ):ℝ)/(m:ℝ)) (((j:ℕ)+1:ℝ)/(m:ℝ)) := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact hu
    · intro hx
      exact ⟨⟨x, h0.trans_lt hx.1, hx.2.trans h1⟩,hx,rfl⟩
  rw [measureReal_def, Measure.restrict_apply_univ,
    law_apply (s := gridCell j) (measurable_subtype_coe measurableSet_Ioc), H, Real.volume_Ioc,
    ENNReal.toReal_ofReal]
  · ring
  · rw [show ((j:ℕ)+1:ℝ)/(m:ℝ) - ((j:ℕ):ℝ)/(m:ℝ) = 1/(m:ℝ) by ring]
    positivity


def BlockL2Center (d : ℕ) := {g : ThresholdDomain d → ℝ //
  ∀ i, Integrable (fun x => g (i,x)) intervalLaw ∧
    Integrable (fun x => (g (i,x))^2) intervalLaw}

noncomputable def blockL2Sq {d : ℕ} (f : ThresholdDomain d → ℝ) (g : BlockL2Center d) : ℝ :=
  (∑ i : Fin d, ∫ x, (f (i,x)-g.val (i,x))^2 ∂intervalLaw)/(d:ℝ)

noncomputable def gridMean {d m : ℕ} (g : BlockL2Center d) (k : Fin (d*m)) : ℝ :=
  (m:ℝ)*∫ x in gridCell (finProdFinEquiv.symm k).2,
    g.val ((finProdFinEquiv.symm k).1,x) ∂intervalLaw

private theorem gridCell_pairs {m : ℕ} : Pairwise (fun i j : Fin m => Disjoint (gridCell i) (gridCell j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hi hj
  exact hij (gridCell_unique hi hj)

private theorem gridCell_union {m : ℕ} (hm : 0 < m) :
    (⋃ j : Fin m, gridCell j) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact Set.mem_iUnion.mpr ⟨gridIndex hm x,gridIndex_mem hm x⟩

theorem gridMean_contracts {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (v : Fin (d*m) → ℝ) (g : BlockL2Center d) :
    sqEuclidean v (gridMean g) ≤ (d*m:ℕ) * blockL2Sq (gridStep hm v) g := by
  classical
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  unfold sqEuclidean blockL2Sq
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have rhs : ((d*m:ℕ):ℝ) *
      ((∑ i : Fin d, ∫ x, (gridStep hm v (i,x)-g.val (i,x))^2 ∂intervalLaw)/(d:ℝ)) =
      ∑ i : Fin d, (m:ℝ) * ∫ x, (gridStep hm v (i,x)-g.val (i,x))^2 ∂intervalLaw := by
    rw [← Finset.mul_sum]
    push_cast
    field_simp <;> ring
  rw [rhs]
  apply Finset.sum_le_sum
  intro i _
  let F : IntervalPoint → ℝ := fun x => (gridStep hm v (i,x)-g.val (i,x))^2
  have eqCell (j : Fin m) (x : IntervalPoint) (hx : x ∈ gridCell j) :
      F x = (v (finProdFinEquiv (i,j))-g.val (i,x))^2 := by
    simp only [F, gridStep, (gridIndex_eq_iff hm x j).2 hx]
  have hfi (j : Fin m) : IntegrableOn F (gridCell j) intervalLaw := by
    let c := v (finProdFinEquiv (i,j))
    have H : Integrable (fun x : IntervalPoint => (c-g.val (i,x))^2) intervalLaw := by
      have hh (x : IntervalPoint) : (c-g.val (i,x))^2 =
          c^2-(2*c)*g.val (i,x)+(g.val (i,x))^2 := by ring
      simp_rw [hh]
      exact ((integrable_const _).sub ((g.property i).1.const_mul _)).add (g.property i).2
    exact H.integrableOn.congr_fun (fun x hx => (eqCell j x hx).symm)
      (measurable_subtype_coe measurableSet_Ioc)
  change _ ≤ (m:ℝ) * ∫ x, F x ∂intervalLaw
  have hsplit : (∫ x, F x ∂intervalLaw) =
      ∑ j : Fin m, ∫ x in gridCell j, F x ∂intervalLaw := by
    rw [← setIntegral_univ, ← gridCell_union hm]
    exact integral_fintype_iUnion (fun _ => measurable_subtype_coe measurableSet_Ioc) gridCell_pairs hfi
  rw [hsplit, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let μ := intervalLaw.restrict (gridCell j)
  have hmj : 0 < μ.real Set.univ := by dsimp [μ]; rw [gridCell_mass]; positivity
  have H := mean_cell_sq_le μ hmj (fun x => g.val (i,x))
    (g.property i).1.integrableOn (g.property i).2.integrableOn (v (finProdFinEquiv (i,j)))
  have e : (∫ x, F x ∂μ) = ∫ x, (v (finProdFinEquiv (i,j))-g.val (i,x))^2 ∂μ :=
    setIntegral_congr_fun (measurable_subtype_coe measurableSet_Ioc) (eqCell j)
  dsimp [μ] at H e
  rw [gridCell_mass, ← e, div_div_eq_mul_div, div_one] at H
  have HH := mul_le_mul_of_nonneg_left H hm0.le
  rw [← mul_assoc, mul_one_div_cancel hm0.ne', one_mul] at HH
  simpa [gridMean, mul_comm] using HH

#print axioms gridCell_mass
#print axioms gridMean_contracts
end CriticalEntropy
