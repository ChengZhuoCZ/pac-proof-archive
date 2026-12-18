import BlockSwitch
import Switching
import Mathlib.Analysis.SpecificLimits.Basic

open scoped BigOperators
namespace CriticalEntropy

noncomputable def blockBase {d m : ℕ} (t : Fin d → Fin (m+1)) (j : Fin (d*m)) : ℝ :=
  finRow m (t (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2 / 2


private theorem blockBase_energy {d m : ℕ} (s t : Fin d → Fin (m+1)) :
    sqEuclidean (blockBase s) (blockBase t) =
      ∑ i, |((s i : ℕ) : ℝ) - ((t i : ℕ) : ℝ)| := by
  classical
  unfold sqEuclidean
  rw [← finProdFinEquiv.sum_comp (fun j => (blockBase s j - blockBase t j)^2),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [blockBase, Equiv.symm_apply_apply]
  have sqswap (u v : ℝ) : (u/2-v/2)^2 = (u-v)^2/4 := by ring
  simp_rw [sqswap, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have energy_eq (s t : Fin (m+1)) :
      (∑ j : Fin m, (finRow m s j - finRow m t j)^2) =
      energy m (row m s) (row m t) := by
    unfold energy
    change (∑ j : Fin m, (row m s (j:ℕ) - row m t (j:ℕ))^2) = _
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => (row m s j - row m t j)^2) m
  rw [energy_eq]
  rcases le_total (s i : ℕ) (t i : ℕ) with h|h
  · rw [switching_energy h (by have := (t i).isLt; omega),
      abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast h)), Nat.cast_sub h]
    ring
  · have hswap : energy m (row m (s i)) (row m (t i)) =
        energy m (row m (t i)) (row m (s i)) := by
      unfold energy
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hswap, switching_energy h (by have := (s i).isLt; omega),
      abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast h)), Nat.cast_sub h]
    ring

private theorem sqEuclidean_two {n : ℕ} (u v y : Fin n → ℝ) :
    sqEuclidean u v ≤ 2*sqEuclidean u y + 2*sqEuclidean v y := by
  unfold sqEuclidean
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg (u i+v i-2*y i)]

theorem kernel_majorant {d m : ℕ} (y : Fin (d*m) → ℝ) :
    ∃ s : Fin d → Fin (m+1), ∀ t,
      (∑ i, |((s i : ℕ) : ℝ) - ((t i : ℕ) : ℝ)|) ≤
          4 * sqEuclidean (blockBase t) y := by
  obtain ⟨s,_,hs⟩ := Finset.exists_min_image Finset.univ
    (fun s : Fin d → Fin (m+1) => sqEuclidean (blockBase s) y) Finset.univ_nonempty
  refine ⟨s, fun t => ?_⟩
  rw [← blockBase_energy]
  have H := hs t (Finset.mem_univ t)
  linarith [sqEuclidean_two (blockBase s) (blockBase t) y]


theorem geometric_kernel {m : ℕ} (s : Fin (m+1)) {L : ℝ}
    (hL : 0 < L) (hL1 : L ≤ 1) :
    (∑ k : Fin (m+1), Real.exp (-L/8 * |((s : ℕ) : ℝ)-((k : ℕ) : ℝ)|)) ≤ 17/L := by
  classical
  let q := Real.exp (-L/8)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    dsimp [q]
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have S := summable_geometric_of_lt_one hq.le hq1
  -- The offset is zero on the left and one on the strict right,
  -- so the unit term at the center is counted only once.
  have part (a : ℕ) (T : Finset (Fin (m+1))) (g : Fin (m+1) → ℕ)
      (hg : Set.InjOn g ↑T)
      (he : ∀ k ∈ T, |((s : ℕ) : ℝ)-((k : ℕ) : ℝ)| = ((a + g k : ℕ):ℝ)) :
      (∑ k ∈ T, Real.exp (-L/8 * |((s : ℕ) : ℝ)-((k : ℕ) : ℝ)|)) ≤ q^a * (1-q)⁻¹ := by
    calc
      _ = q^a * ∑ k ∈ T, q^(g k) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [he k hk, ← pow_add]
        dsimp [q]
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      _ = q^a * ∑ b ∈ T.image g, q^b := by rw [Finset.sum_image hg]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq.le _)
        rw [← tsum_geometric_of_lt_one hq.le hq1]
        exact S.sum_le_tsum _ (fun _ _ => pow_nonneg hq.le _)
  have h₁ := part 0 (Finset.univ.filter (fun k : Fin (m+1) => k ≤ s))
    (fun k => (s:ℕ)-(k:ℕ)) (by
      intro i hi j hj h
      have hi' : (i:ℕ) ≤ (s:ℕ) := (Finset.mem_filter.mp hi).2
      have hj' : (j:ℕ) ≤ (s:ℕ) := (Finset.mem_filter.mp hj).2
      apply Fin.ext
      dsimp at h
      omega) (by
      intro k hk
      have h : (k:ℕ) ≤ (s:ℕ) := (Finset.mem_filter.mp hk).2
      rw [Nat.zero_add, Nat.cast_sub h, abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast h))])
  have h₂ := part 1 (Finset.univ.filter (fun k : Fin (m+1) => ¬ k ≤ s))
    (fun k => (k:ℕ)-(s:ℕ)-1) (by
      intro i hi j hj h
      have hi' : ¬(i:ℕ) ≤ (s:ℕ) := (Finset.mem_filter.mp hi).2
      have hj' : ¬(j:ℕ) ≤ (s:ℕ) := (Finset.mem_filter.mp hj).2
      apply Fin.ext
      dsimp at h
      omega) (by
      intro k hk
      have h' : ¬ (k:ℕ) ≤ (s:ℕ) := (Finset.mem_filter.mp hk).2
      have h : (s:ℕ) ≤ (k:ℕ) := by omega
      have hd : 1 + ((k:ℕ)-(s:ℕ)-1) = (k:ℕ)-(s:ℕ) := by omega
      rw [hd, Nat.cast_sub h, abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast h))]
      ring)
  have HUGE : (∑ k : Fin (m+1), Real.exp (-L/8 * |((s : ℕ) : ℝ)-((k : ℕ) : ℝ)|)) ≤
      (1-q)⁻¹ + q * (1-q)⁻¹ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (m+1) => k ≤ s)]
    simpa only [pow_zero, one_mul, pow_one] using add_le_add h₁ h₂
  have hp : 0 < 1-q := sub_pos.mpr hq1
  have hqle : q*(1+L/8) ≤ 1 := by
    calc
      _ ≤ q*Real.exp (L/8) := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (L/8)]) hq.le
      _ = 1 := by dsimp [q]; rw [← Real.exp_add, show -L/8+L/8 = 0 by ring, Real.exp_zero]
  apply HUGE.trans
  have ht : q / (1-q) ≤ 8/L := by
    apply (div_le_div_iff₀ hp hL).2
    nlinarith only [hqle]
  have heq : (1-q)⁻¹ + q * (1-q)⁻¹ = 1 + 2*(q/(1-q)) := by
    field_simp [hp.ne']
    <;> ring
  rw [heq]
  calc
    _ ≤ 1 + 2*(8/L) := add_le_add_left (mul_le_mul_of_nonneg_left ht (by norm_num)) _
    _ = (L+16)/L := by field_simp <;> ring
    _ ≤ 17/L := div_le_div_of_nonneg_right (by linarith) hL.le

#print axioms kernel_majorant
#print axioms geometric_kernel
end CriticalEntropy
