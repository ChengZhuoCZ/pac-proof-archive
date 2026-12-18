import BlockMGF
import CoverCounting

open scoped BigOperators
namespace CriticalEntropy

theorem blockSwitch_finite {d m : ℕ} {a : ℝ} : (blockSwitch d m a).Finite := by
  have h : blockSwitch d m a = Set.range
      (fun p : (Fin d → Fin (m+1)) × (Fin (d*m) → Bool) => blockRow a p.1 p.2) := by
    ext x
    constructor
    · rintro ⟨t,b,rfl⟩
      exact ⟨(t,b),rfl⟩
    · rintro ⟨⟨t,b⟩,rfl⟩
      exact ⟨t,b,rfl⟩
  rw [h]
  exact Set.finite_range _

theorem blockSwitch_closed_cover_lower {d m k : ℕ} (hm : 2 ≤ m) {ε : ℝ}
    (he : 0 < ε) (he1 : ε < 1)
    (h : Covers (blockSwitch d m ((1-1/(m:ℝ))/2)) (1/2+ε) k false) :
    (min (m:ℝ) ε⁻¹ / (17 * Real.exp (5/2)))^d ≤ (k:ℝ) := by
  classical
  let a : ℝ := (1-1/(m:ℝ))/2
  let M : ℝ := min (m:ℝ) ε⁻¹
  let L : ℝ := M/(m:ℝ)
  let r : ℝ := 1/2+ε
  let n : ℝ := ((d*m : ℕ):ℝ)
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  have hM0 : 0 < M := lt_min hm0 (inv_pos.mpr he)
  have hMm : M ≤ m := min_le_left _ _
  have hMe : M ≤ ε⁻¹ := min_le_right _ _
  have hL0 : 0 < L := div_pos hM0 hm0
  have hL1 : L ≤ 1 := (div_le_one hm0).2 hMm
  have hinv : 0 < 1/(m:ℝ) := by positivity
  have ha : 0 ≤ a := by
    dsimp [a]
    have h' := (div_le_iff₀ hm0).2 (show (1:ℝ) ≤ 1*m by linarith)
    linarith
  have ha1 : a ≤ 1/2 := by dsimp [a]; linarith
  have hME : M*ε ≤ 1 := by
    calc
      _ ≤ ε⁻¹*ε := mul_le_mul_of_nonneg_right hMe he.le
      _ = 1 := inv_mul_cancel₀ he.ne'
  have hLM : L*n = d*M := by dsimp [L,n]; push_cast; field_simp <;> ring
  have hexp : L*n*(r^2-a^2) ≤ (d:ℝ)*(5/2) := by
    rw [hLM, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hE2 : M*ε*ε ≤ 1 := by
      calc
        _ ≤ 1*ε := mul_le_mul_of_nonneg_right hME he.le
        _ ≤ 1 := by linarith
    have hMm' : M*(1/(m:ℝ)) ≤ 1 := by
      rw [mul_one_div]
      exact (div_le_one hm0).2 hMm
    have H := mul_nonneg hM0.le (sq_nonneg (1/(m:ℝ)))
    change M * ((1/2+ε)^2-((1-1/(m:ℝ))/2)^2) ≤ _
    nlinarith only [hME,hE2,hMm',H]
  let e := Real.exp (5/2)
  let A : ℝ := 2^(d*m)
  let B : ℝ := A * Real.exp (-L*n*a^2) * (17/L)^d
  let x (p : (Fin d → Fin (m+1)) × (Fin (d*m) → Bool)) := blockRow a p.1 p.2
  have hB (y : Fin (d*m) → ℝ) : (∑ i, Real.exp (-L * sqEuclidean (x i) y)) ≤ B := by
    obtain ⟨s,hs⟩ := kernel_majorant y
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ t : Fin d → Fin (m+1), A * Real.exp (-L*n*a^2-L/2*sqEuclidean (blockBase t) y) :=
        Finset.sum_le_sum (fun t _ => blockSwitch_mgf t y hL0.le hL1 ha ha1)
      _ ≤ ∑ t : Fin d → Fin (m+1), A * Real.exp (-L*n*a^2) *
            (∏ i : Fin d, Real.exp (-L/8 * |((s i : ℕ) : ℝ) - ((t i : ℕ) : ℝ)|)) := by
        apply Finset.sum_le_sum
        intro t _
        rw [← Real.exp_sum, ← Finset.mul_sum]
        have hre (u v : ℝ) : A * Real.exp u * Real.exp v = A * Real.exp (u+v) := by
          rw [mul_assoc, Real.exp_add]
        rw [hre]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by dsimp [A]; positivity)
        have H := mul_nonneg hL0.le (sub_nonneg.mpr (hs t))
        nlinarith only [H]
      _ = A * Real.exp (-L*n*a^2) *
          ∏ i : Fin d, ∑ j : Fin (m+1), Real.exp (-L/8 * |((s i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) := by
        rw [← Finset.mul_sum, Fintype.prod_sum]
      _ ≤ B := by
        unfold B
        apply mul_le_mul_of_nonneg_left _ (by dsimp [A]; positivity)
        have H := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin d)))
          (fun i _ => Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le))
          (fun i _ => geometric_kernel (s i) hL0 hL1)
        simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using H
  have hc := coverCount_exp (V := blockSwitch d m a) hL0.le x (fun p => ⟨p.1,p.2,rfl⟩) h hB
  have hcard : (Fintype.card ((Fin d → Fin (m+1)) × (Fin (d*m) → Bool)) : ℝ) =
      ((m:ℝ)+1)^d * A := by
    norm_num [Fintype.card_prod, Fintype.card_fun, A]
  rw [hcard] at hc
  change (((m:ℝ)+1)^d * A) * Real.exp (-L*(n*r^2)) ≤ (k:ℝ)*B at hc
  have h10 : 0 < A * Real.exp (-L*(n*r^2)) := by dsimp [A]; positivity
  have h11 : ((m:ℝ)+1)^d ≤ (k:ℝ) * ((17/L)^d * Real.exp (L*n*(r^2-a^2))) := by
    apply le_of_mul_le_mul_right _ h10
    convert hc using 1
    · ring
    · unfold B
      calc
        _ = (k:ℝ)*A*(17/L)^d *
            (Real.exp (L*n*(r^2-a^2)) * Real.exp (-L*(n*r^2))) := by ring
        _ = _ := by
          rw [← Real.exp_add, show L*n*(r^2-a^2)+ -L*(n*r^2) = -L*n*a^2 by ring]
          ring
  have h12 : ((m:ℝ)+1)^d ≤ (k:ℝ) * ((17/L)*e)^d := by
    apply h11.trans
    rw [mul_pow, ← Real.exp_nat_mul]
    gcongr
  have h13 : ((m:ℝ)+1)^d / ((17/L)*e)^d ≤ (k:ℝ) :=
    (div_le_iff₀ (by dsimp [e]; positivity : 0 < ((17/L)*e)^d)).2 (by simpa [mul_comm] using h12)
  change (M/(17*e))^d ≤ (k:ℝ)
  apply le_trans _ h13
  rw [← div_pow]
  apply pow_le_pow_left₀ (by dsimp [e]; positivity) _ d
  calc
    M/(17*e) = (m:ℝ)/(17/L*e) := by
      dsimp [L]
      field_simp [ne_of_gt hM0, ne_of_gt hm0, show e ≠ 0 from (Real.exp_pos _).ne']
      <;> ring
    _ ≤ ((m:ℝ)+1)/(17/L*e) := div_le_div_of_nonneg_right (by linarith) (by dsimp [e]; positivity)

#print axioms blockSwitch_finite
#print axioms blockSwitch_closed_cover_lower
end CriticalEntropy
