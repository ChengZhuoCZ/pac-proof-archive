import ThresholdClass
import Mathlib.Algebra.Order.Floor.Ring

namespace CriticalEntropy

abbrev IntervalPoint := Set.Ioc (0 : ℝ) 1

def gridCell {m : ℕ} (j : Fin m) : Set IntervalPoint :=
  {x | ((j:ℕ):ℝ)/(m:ℝ) < (x:ℝ) ∧ (x:ℝ) ≤ ((j:ℕ)+1 : ℝ)/(m:ℝ)}

private theorem gridCell_measurable {m : ℕ} (j : Fin m) : MeasurableSet (gridCell j) :=
  measurable_subtype_coe measurableSet_Ioc

theorem gridCell_unique {m : ℕ} {i j : Fin m} {x : IntervalPoint}
    (hi : x ∈ gridCell i) (hj : x ∈ gridCell j) : i = j := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  rcases lt_trichotomy i j with h|h|h
  · have H : (((i:ℕ):ℝ)+1) ≤ (j:ℕ) := by exact_mod_cast (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge (hi.2.trans (div_le_div_of_nonneg_right H hm.le)) hj.1).elim
  · exact h
  · have H : (((j:ℕ):ℝ)+1) ≤ (i:ℕ) := by exact_mod_cast (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge (hj.2.trans (div_le_div_of_nonneg_right H hm.le)) hi.1).elim

private theorem gridCell_exists {m : ℕ} (hm : 0 < m) (x : IntervalPoint) :
    ∃ j : Fin m, x ∈ gridCell j := by
  let k := ⌈(m:ℝ)*(x:ℝ)⌉₊
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hall : (m:ℝ)*(x:ℝ) ≤ m := by
    have H := mul_le_mul_of_nonneg_left x.property.2 hmp.le
    simpa using H
  have hkm : k ≤ m := Nat.ceil_le.mpr hall
  have hk : 0 < k := Nat.ceil_pos.mpr (mul_pos hmp x.property.1)
  have hk' : k-1+1 = k := by omega
  refine ⟨⟨k-1,by omega⟩, ?_⟩
  constructor
  · apply (div_lt_iff₀ hmp).2
    have hh : (k:ℝ) < (m:ℝ)*(x:ℝ)+1 := Nat.ceil_lt_add_one (mul_nonneg hmp.le x.property.1.le)
    have he : ((k-1:ℕ):ℝ)+1 = (k:ℝ) := by exact_mod_cast hk'
    change ((k-1:ℕ):ℝ) < (x:ℝ)*m
    rw [mul_comm]
    linarith
  · apply (le_div_iff₀ hmp).2
    have hh := Nat.le_ceil ((m:ℝ)*(x:ℝ))
    have he : ((k-1:ℕ):ℝ)+1 = (k:ℝ) := by exact_mod_cast hk'
    change (x:ℝ)*m ≤ ((k-1:ℕ):ℝ)+1
    rw [he, mul_comm]
    exact hh

noncomputable def gridIndex {m : ℕ} (hm : 0 < m) (x : IntervalPoint) : Fin m :=
  (gridCell_exists hm x).choose

theorem gridIndex_mem {m : ℕ} (hm : 0 < m) (x : IntervalPoint) :
    x ∈ gridCell (gridIndex hm x) := (gridCell_exists hm x).choose_spec

theorem gridIndex_eq_iff {m : ℕ} (hm : 0 < m) (x : IntervalPoint) (j : Fin m) :
    gridIndex hm x = j ↔ x ∈ gridCell j :=
  ⟨fun h => h ▸ gridIndex_mem hm x, fun h => gridCell_unique (gridIndex_mem hm x) h⟩

theorem gridIndex_measurable {m : ℕ} (hm : 0 < m) : Measurable (gridIndex hm) := by
  classical
  apply measurable_to_countable'
  intro i
  convert gridCell_measurable i using 1
  ext x
  exact gridIndex_eq_iff hm x i

noncomputable def gridStep {d m : ℕ} (hm : 0 < m) (v : Fin (d*m) → ℝ)
    (p : ThresholdDomain d) : ℝ :=
  v (finProdFinEquiv (p.1,gridIndex hm p.2))

theorem gridStep_measurable {d m : ℕ} (hm : 0 < m) (v : Fin (d*m) → ℝ) :
    Measurable (gridStep hm v) :=
  (measurable_of_finite (v ∘ finProdFinEquiv)).comp
    (measurable_fst.prodMk ((gridIndex_measurable hm).comp measurable_snd))


theorem gridStep_mem_threshold {d m : ℕ} (hm : 0 < m) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a < 1/2) {v : Fin (d*m) → ℝ}
    (hv : v ∈ blockSwitch d m a) : gridStep hm v ∈ thresholdClass d := by
  obtain ⟨t,b,rfl⟩ := hv
  have hmr : 0 < (m:ℝ) := by exact_mod_cast hm
  refine ⟨gridStep_measurable hm _, ?_, ?_⟩
  · intro p
    unfold gridStep blockRow finRow
    simp only [Equiv.symm_apply_apply]
    split <;> split <;> refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith
  · let T (i : Fin d) : ℝ := ((t i:ℕ):ℝ)/(m:ℝ)
    refine ⟨T, ?_, ?_⟩
    · intro i
      have hi : (t i:ℕ) ≤ m := Nat.le_of_lt_succ (t i).isLt
      exact ⟨by unfold T; positivity, (div_le_one hmr).2 (by exact_mod_cast hi)⟩
    · intro p
      let j := gridIndex hm p.2
      have hj : p.2 ∈ gridCell j := gridIndex_mem hm p.2
      have hhi : (p.2:ℝ) ≤ ((j:ℕ)+1:ℝ)/(m:ℝ) := hj.2
      have hlo : ((j:ℕ):ℝ)/(m:ℝ) < (p.2:ℝ) := hj.1
      unfold gridStep blockRow finRow
      simp only [Equiv.symm_apply_apply]
      change 0 < (if (j:ℕ) < (t p.1:ℕ) then 1 else -1)/2 +
        (if b (finProdFinEquiv (p.1,j)) then a else -a) ↔ _ 
      split
      · rename_i hlt
        have h : (((j:ℕ):ℝ)+1) ≤ (t p.1:ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hp : (p.2:ℝ) ≤ T p.1 := hhi.trans (div_le_div_of_nonneg_right h hmr.le)
        simp [hp]
        split <;> linarith
      · rename_i hlt
        have h : ((t p.1:ℕ):ℝ) ≤ (j:ℕ) := by exact_mod_cast Nat.le_of_not_gt hlt
        have hp : ¬ (p.2:ℝ) ≤ T p.1 :=
          not_le.mpr ((div_le_div_of_nonneg_right h hmr.le).trans_lt hlo)
        simp [hp]
        split <;> linarith

#print axioms gridStep_measurable
#print axioms gridStep_mem_threshold
end CriticalEntropy
