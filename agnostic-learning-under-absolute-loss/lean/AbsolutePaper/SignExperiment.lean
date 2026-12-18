import AbsolutePaper.HardFamily
import AbsolutePaper.LowerTesting
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
namespace AbsolutePAC.Lower

noncomputable local instance {I : Type*} : DecidableEq I := Classical.decEq I

noncomputable def biasMass (b : ℝ) (s : Bool) : ℝ := (1+ b*sign s)/2

noncomputable def signMass {I : Type*} [Fintype I] (b : I → ℝ) (s : I → Bool) : ℝ :=
  ∏ i, biasMass (b i) (s i)

noncomputable def signExpectation {I : Type*} [Fintype I] (b : I → ℝ) (f : (I → Bool) → ℝ) : ℝ :=
  ∑ s, signMass b s * f s

theorem biasMass_nonneg {b : ℝ} (hb : |b| ≤ 1) (s : Bool) : 0 ≤ biasMass b s := by
  have h := abs_le.mp hb
  cases s <;> simp [biasMass,sign] <;> linarith

@[simp] theorem biasMass_sum (b : ℝ) : ∑ s, biasMass b s = 1 := by
  rw [Fintype.univ_bool, Finset.sum_insert (by simp), Finset.sum_singleton]
  simp [biasMass,sign]
  ring

theorem signMass_nonneg {I : Type*} [Fintype I] {b : I → ℝ}
    (hb : ∀ i, |b i| ≤ 1) (s : I → Bool) : 0 ≤ signMass b s :=
  Finset.prod_nonneg (fun i _ => biasMass_nonneg (hb i) _)

@[simp] theorem signMass_sum {I : Type*} [Fintype I] (b : I → ℝ) : ∑ s, signMass b s = 1 := by
  classical
  unfold signMass
  rw [← Fintype.prod_sum]
  simp only [biasMass_sum, Finset.prod_const_one]

theorem signExpectation_product {I : Type*} [Fintype I] (b : I → ℝ) (g : I → Bool → ℝ) :
    signExpectation b (fun s => ∏ i, g i (s i)) =
      ∏ i, ∑ u, biasMass (b i) u * g i u := by
  classical
  unfold signExpectation signMass
  simp only [← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

theorem signExpectation_mono {I : Type*} [Fintype I] {b : I → ℝ}
    (hb : ∀ i, |b i| ≤ 1) {f g : (I → Bool) → ℝ} (hfg : ∀ s, f s ≤ g s) :
    signExpectation b f ≤ signExpectation b g :=
  Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hfg s) (signMass_nonneg hb s))

theorem signExpectation_const {I : Type*} [Fintype I] (b : I → ℝ) (c : ℝ) :
    signExpectation b (fun _ => c) = c := by
  unfold signExpectation
  rw [← Finset.sum_mul, signMass_sum, one_mul]

theorem signExpectation_coordinate {I : Type*} [Fintype I] (b : I → ℝ) (i : I) (f : Bool → ℝ) :
    signExpectation b (fun s => f (s i)) = ∑ u, biasMass (b i) u * f u := by
  classical
  let g (j : I) (u : Bool) := if j=i then f u else 1
  have H := signExpectation_product b g
  have hprod (s : I → Bool) : (∏ j, g j (s j)) = f (s i) := by
    rw [Finset.prod_eq_single i]
    · simp [g]
    · intro j _ hj
      simp [g,hj]
    · simp
  have hprod' : (∏ j, ∑ u, biasMass (b j) u * g j u) = ∑ u, biasMass (b i) u * f u := by
    rw [Finset.prod_eq_single i]
    · simp [g]
    · intro j _ hj
      simp only [g, if_neg hj, mul_one, biasMass_sum]
    · simp
  simpa only [hprod, hprod'] using H

theorem signExpectation_two {I : Type*} [Fintype I] (b : I → ℝ) {i j : I} (hij : i ≠ j)
    (f g : Bool → ℝ) : signExpectation b (fun s => f (s i)*g (s j)) =
      (∑ u, biasMass (b i) u * f u) * (∑ u, biasMass (b j) u * g u) := by
  classical
  let q (k : I) (u : Bool) := if k=i then f u else if k=j then g u else 1
  have H := signExpectation_product b q
  have prod_two (Q : I → ℝ) (hQ : ∀ k, k ≠ i → k ≠ j → Q k = 1) :
      (∏ k, Q k) = Q i*Q j := by
    have hs : ({i,j} : Finset I) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hs (fun k _ hk => hQ k
      (by intro h; subst k; simp at hk) (by intro h; subst k; simp at hk))]
    simp [Finset.prod_insert, hij]
  have hprod (s : I → Bool) : (∏ k, q k (s k)) = f (s i)*g (s j) := by
    rw [prod_two _ (by intro k hki hkj; simp only [q, if_neg hki, if_neg hkj, mul_one, biasMass_sum])]
    simp [q,hij.symm]
  have hprod' : (∏ k, ∑ u, biasMass (b k) u * q k u) =
      (∑ u, biasMass (b i) u * f u) * (∑ u, biasMass (b j) u * g u) := by
    rw [prod_two _ (by intro k hki hkj; simp only [q, if_neg hki, if_neg hkj, mul_one, biasMass_sum])]
    simp [q,hij.symm]
  simpa only [hprod,hprod'] using H

@[simp] theorem biasMass_centered (b : ℝ) : ∑ s, biasMass b s * (sign s-b) = 0 := by
  rw [Fintype.univ_bool, Finset.sum_insert (by simp), Finset.sum_singleton]
  simp [biasMass,sign]
  ring

theorem biasMass_centered_sq (b : ℝ) :
    ∑ s, biasMass b s * (sign s-b)^2 = 1-b^2 := by
  rw [Fintype.univ_bool, Finset.sum_insert (by simp), Finset.sum_singleton]
  simp [biasMass,sign]
  ring

#print axioms signExpectation_two
end AbsolutePAC.Lower
