import BlockSwitch
import Mathlib.Algebra.Order.Floor.Ring

open scoped BigOperators
namespace CriticalEntropy

theorem blockSwitch_open_cover_upper {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m)
    {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) :
    ∃ k, Covers (blockSwitch d m ((1-1/(m:ℝ))/2)) (1/2+ε) k true ∧
      (k:ℝ) ≤ (1+min (m:ℝ) ε⁻¹)^d := by
  classical
  let a : ℝ := (1-1/(m:ℝ))/2
  let p : ℕ := ⌊(m:ℝ)*ε⌋₊
  let q := p+1
  let K := m/q+1
  have hq : 0 < q := by dsimp [q]; omega
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hqR : (m:ℝ)*ε < q := by
    dsimp [q,p]
    push_cast
    exact Nat.lt_floor_add_one _
  have hpR : (p:ℝ) ≤ (m:ℝ)*ε := Nat.floor_le (by positivity)
  have ha : 0 ≤ a := by
    dsimp [a]
    have H : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have HH := (div_le_iff₀ hm0).2 (show (1:ℝ) ≤ 1*m by simpa using H)
    linarith
  have ha' : a ≤ 1/2 := by dsimp [a]; linarith [one_div_pos.mpr hm0]
  let z (v : Fin d → Fin K) (i : Fin d) (j : Fin m) : ℝ :=
    if (j:ℕ) < (v i:ℕ)*q then 1/2
    else if (j:ℕ) < (v i:ℕ)*q+p then 0 else -1/2
  let e : Fin (K^d) ≃ (Fin d → Fin K) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_fun])
  let E : Fin d × Fin m ≃ Fin (d*m) := finProdFinEquiv
  refine ⟨K^d, ⟨fun b j => z (e b) (E.symm j).1 (E.symm j).2, ?_⟩, ?_⟩
  · rintro _ ⟨t,b,rfl⟩
    let v (i : Fin d) : Fin K :=
      ⟨(t i:ℕ)/q, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ (t i).isLt))⟩
    refine ⟨e.symm v, ?_⟩
    change sqEuclidean (blockRow a t b) (fun j => z (e (e.symm v)) (E.symm j).1 (E.symm j).2) < _
    rw [Equiv.apply_symm_apply]
    unfold sqEuclidean
    rw [← E.sum_comp, Fintype.sum_prod_type]
    have block (i : Fin d) :
        (∑ j : Fin m, (blockRow a t b (E (i,j)) - z v (E.symm (E (i,j))).1 (E.symm (E (i,j))).2)^2)
          ≤ (m:ℝ)*a^2+p := by
      let s := (v i:ℕ)*q
      have slo : s ≤ (t i:ℕ) := Nat.div_mul_le_self _ _
      have sup : (t i:ℕ) ≤ s+p := by
        have H : (t i:ℕ)%q+s = (t i:ℕ) := by
          simpa [s,v,Nat.mul_comm] using Nat.mod_add_div (t i:ℕ) q
        have H' := Nat.mod_lt (t i:ℕ) hq
        omega
      let J := Finset.univ.filter (fun j : Fin m => s ≤ (j:ℕ) ∧ (j:ℕ) < s+p)
      have cardJ : J.card ≤ p := by
        have H := Finset.card_le_card_of_injOn (s := J) (t := Finset.range p)
          (fun j : Fin m => (j:ℕ)-s) (by
            intro j hj
            have H := (Finset.mem_filter.mp hj).2
            apply Finset.mem_range.mpr
            change (j:ℕ)-s < p
            omega) (by
            intro j hj k hk h
            have Hj := (Finset.mem_filter.mp hj).2
            have Hk := (Finset.mem_filter.mp hk).2
            apply Fin.ext
            change (j:ℕ)-s = (k:ℕ)-s at h
            omega)
        simpa using H
      have term (j : Fin m) :
          (blockRow a t b (E (i,j))-z v (E.symm (E (i,j))).1 (E.symm (E (i,j))).2)^2 ≤
            a^2+(if j ∈ J then 1 else 0) := by
        simp only [Equiv.symm_apply_apply]
        have hp : E = finProdFinEquiv := rfl
        unfold blockRow finRow z
        simp only [← hp, Equiv.symm_apply_apply]
        change ( ((if (j:ℕ)<(t i:ℕ) then 1 else -1)/2 +
            (if b (E (i,j)) then a else -a)) -
          (if (j:ℕ)<s then 1/2 else if (j:ℕ)<s+p then 0 else -1/2))^2 ≤ _
        by_cases hj : (j:ℕ)<s
        · have hjt : (j:ℕ)<(t i:ℕ) := by omega
          have hJ : j ∉ J := by simp [J, Nat.not_le.mpr hj]
          simp [hj,hjt,hJ]
        · by_cases hjs : (j:ℕ)<s+p
          · have hJ : j ∈ J := by simp [J, Nat.le_of_not_gt hj, hjs]
            simp [hj,hjs,hJ]
            split <;> split <;> nlinarith
          · have hjt : ¬ (j:ℕ)<(t i:ℕ) := by omega
            have hJ : j ∉ J := by simp [J,hjs]
            simp [hj,hjs,hjt,hJ]
      calc
        _ ≤ ∑ j : Fin m, (a^2+(if j ∈ J then 1 else 0)) := Finset.sum_le_sum (fun j _ => term j)
        _ = (m:ℝ)*a^2+J.card := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          simp
        _ ≤ _ := by gcongr
    calc
      _ ≤ ∑ _ : Fin d, ((m:ℝ)*a^2+p) := Finset.sum_le_sum (fun i _ => block i)
      _ = (d:ℝ)*((m:ℝ)*a^2+p) := by simp [mul_add]
      _ < _ := by
        push_cast
        rw [mul_assoc]
        apply mul_lt_mul_of_pos_left _ (by exact_mod_cast hd)
        have H : a^2 ≤ 1/4 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha')]
        have HH := mul_le_mul_of_nonneg_left H hm0.le
        nlinarith [mul_pos hm0 (sq_pos_of_pos he)]
  · push_cast
    apply pow_le_pow_left₀ (by positivity)
    dsimp [K]
    push_cast
    rw [add_comm]
    gcongr
    apply le_min
    · exact_mod_cast Nat.div_le_self m q
    · rw [← one_div]
      apply (le_div_iff₀ he).2
      have h1 : ((m/q:ℕ):ℝ)*(q:ℝ) ≤ m := by exact_mod_cast Nat.div_mul_le_self m q
      have h2 := mul_le_mul_of_nonneg_left hqR.le (show 0 ≤ ((m/q:ℕ):ℝ) by positivity)
      have h3 : (m:ℝ)*(((m/q:ℕ):ℝ)*ε) ≤ m := by nlinarith only [h1,h2]
      have H := le_of_mul_le_mul_left (show (m:ℝ)*(((m/q:ℕ):ℝ)*ε) ≤ m*1 by simpa using h3) hm0
      exact H

#print axioms blockSwitch_open_cover_upper
end CriticalEntropy
