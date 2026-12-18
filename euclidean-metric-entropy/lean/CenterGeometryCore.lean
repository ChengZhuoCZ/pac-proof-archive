import CenterLimits

-- Source: CenterDyadic

open scoped BigOperators
namespace CenterCount

theorem finite_dyadic_squares (n : ℕ) :
    (∑ j ∈ Finset.range n, ((2 : ℝ)^j)^2) = ((4 : ℝ)^n - 1) / 3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show (4 : ℝ)^(n+1) = 4^n*4 from pow_succ 4 n]
    have hh : ((2 : ℝ)^n)^2 = (4 : ℝ)^n := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    rw [hh]
    ring

theorem finite_dyadic_squares_top (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), ((2 : ℝ)^j)^2) ≤ (4/3) * ((2 : ℝ)^n)^2 := by
  rw [finite_dyadic_squares, pow_succ]
  have hh : ((2 : ℝ)^n)^2 = (4 : ℝ)^n := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  rw [hh]
  linarith

end CenterCount
#print axioms CenterCount.finite_dyadic_squares
#print axioms CenterCount.finite_dyadic_squares_top

namespace CenterCount

theorem cutoff_dyadic_square_sum (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (∑ j ∈ (Finset.range n).filter (fun j => (2 : ℝ)^j < x), ((2 : ℝ)^j)^2) ≤
      (4/3)*x^2 := by
  classical
  let S := (Finset.range n).filter (fun j => (2 : ℝ)^j < x)
  by_cases hS : S.Nonempty
  · let m := S.max' hS
    have hm : (2 : ℝ)^m < x := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hsub : S ⊆ Finset.range (m+1) := by
      intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S j hj))
    calc
      _ ≤ ∑ j ∈ Finset.range (m+1), ((2 : ℝ)^j)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
      _ ≤ (4/3)*((2 : ℝ)^m)^2 := finite_dyadic_squares_top m
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hm.le 2) (by norm_num)
  · have hz : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    change (∑ j ∈ S, ((2 : ℝ)^j)^2) ≤ _
    rw [hz, Finset.sum_empty]
    positivity

theorem error_profile_dyadic_sum (n : ℕ) (e : ℝ) (he : 0 ≤ e) :
    2*(∑ j ∈ (Finset.range n).filter (fun j => (2 : ℝ)^j < 16*e), ((2 : ℝ)^j)^2) ≤
      (2048/3)*e^2 := by
  have h := cutoff_dyadic_square_sum n (16*e) (by positivity)
  nlinarith

end CenterCount
#print axioms CenterCount.cutoff_dyadic_square_sum
#print axioms CenterCount.error_profile_dyadic_sum

-- Source: CenterDyadicMass

open scoped BigOperators
namespace CenterCount

/-- One occupied dyadic scale already captures at least a quarter of the
squared integer displacement. At displacement zero, the sum is simply zero. -/
theorem dyadic_displacement_capture (n D : ℕ) (hDtop : D < 2^(n+1)) :
    (D : ℝ)^2 / 4 ≤
      ∑ j ∈ (Finset.range (n+1)).filter (fun j => 2^j ≤ D), ((2 : ℝ)^j)^2 := by
  by_cases hD : D = 0
  · simp only [hD, Nat.cast_zero, zero_pow (by decide : (2:ℕ) ≠ 0), zero_div]
    exact Finset.sum_nonneg (fun j _ => by positivity)
  let S := (Finset.range (n+1)).filter (fun j => 2^j ≤ D)
  have hS : S.Nonempty := by
    refine ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
    simpa using (show 1 ≤ D by omega)
  let j := S.max' hS
  have hj : j ∈ S := Finset.max'_mem S hS
  have hjn : j ≤ n := by
    have h := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    omega
  have htop : D < 2^(j+1) := by
    by_cases h : j = n
    · simpa only [h] using hDtop
    · apply lt_of_not_ge
      intro hbad
      have hj1 : j+1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hbad⟩
      have := Finset.le_max' S (j+1) hj1
      omega
  have hD2 : (D : ℝ) < (2 : ℝ)^j * 2 := by
    rw [← pow_succ]
    exact_mod_cast htop
  have hDhalf : (D : ℝ)/2 ≤ (2:ℝ)^j := by linarith
  calc
    _ = ((D : ℝ)/2)^2 := by ring
    _ ≤ ((2 : ℝ)^j)^2 := pow_le_pow_left₀ (by positivity) hDhalf 2
    _ ≤ _ := Finset.single_le_sum (f := fun i : ℕ => ((2 : ℝ)^i)^2) (fun i hi => by positivity) hj

/-- A shift of one dyadic level changes the squared weight by four.
This gives the exact 5 factor in the weighted median gap bounds. -/
theorem dyadic_tails_shift (n : ℕ) (p a : ℕ → ℝ)
    (hp : ∀ j, 0 ≤ p j) (ha₀ : a 0 ≤ p 0) (hshift : ∀ j, a (j+1) ≤ p j) :
    (∑ j ∈ Finset.range (n+1), ((2 : ℝ)^j)^2 * a j) ≤
      5 * ∑ j ∈ Finset.range (n+1), ((2 : ℝ)^j)^2 * p j := by
  have hsum : (∑ j ∈ Finset.range n, ((2 : ℝ)^j)^2 * p j) ≤
      ∑ j ∈ Finset.range (n+1), ((2 : ℝ)^j)^2 * p j :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans (Nat.lt_succ_self n)))
      (fun i _ _ => mul_nonneg (sq_nonneg _) (hp i))
  have hzero : p 0 ≤ ∑ j ∈ Finset.range (n+1), ((2 : ℝ)^j)^2 * p j := by
    simpa using Finset.single_le_sum (f := fun j => ((2 : ℝ)^j)^2 * p j)
      (fun i _ => mul_nonneg (sq_nonneg _) (hp i))
      (Finset.mem_range.mpr (Nat.zero_lt_succ n))
  have hshift' : (∑ j ∈ Finset.range n, ((2 : ℝ)^(j+1))^2 * a (j+1)) ≤
      4 * ∑ j ∈ Finset.range n, ((2 : ℝ)^j)^2 * p j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    calc
      _ ≤ ((2 : ℝ)^(j+1))^2 * p j := mul_le_mul_of_nonneg_left (hshift j) (sq_nonneg _)
      _ = _ := by rw [pow_succ]; ring
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_pow, one_mul]
  linarith

end CenterCount
#print axioms CenterCount.dyadic_displacement_capture
#print axioms CenterCount.dyadic_tails_shift

-- Source: CenterMargin

namespace CenterCount

/-- Dyadic gap separating threshold after reorienting a median to zero:
the threshold is a half-integer relative to the half-integer median. -/
theorem midpoint_margin (r : ℕ) (hr : r = 1 ∨ r = 2 ∨ ∃ s : ℕ, 0 < s ∧ r = 4*s) :
    ∃ u : ℤ, let a := (u : ℝ) + 1/2
      0 < a ∧ a < (r : ℝ) ∧
      (∀ D : ℤ, (r : ℝ) ≤ D → (r : ℝ)/8 ≤ (D : ℝ) - a) ∧
      (∀ D : ℤ, (D : ℝ) ≤ (r : ℝ)/2 → (r : ℝ)/8 ≤ a - (D : ℝ)) := by
  rcases hr with h | h | ⟨s,hs,h⟩
  · subst r
    refine ⟨0, by norm_num, by norm_num, ?_, ?_⟩
    · intro D hD
      norm_num at *
      linarith
    · intro D hD
      have hh : D ≤ 0 := by
        by_contra! hh
        have hh' : (1 : ℤ) ≤ D := by omega
        have hh'' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hh'
        norm_num at hD
        linarith
      have hh' : (D : ℝ) ≤ 0 := by exact_mod_cast hh
      norm_num
      linarith
  · subst r
    refine ⟨1, by norm_num, by norm_num, ?_, ?_⟩ <;>
      intro D hD <;> norm_num at * <;> linarith
  · subst r
    have hs' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    refine ⟨3*(s : ℤ)-1, ?_, ?_, ?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith
    · intro D hD
      push_cast at *
      linarith
    · intro D hD
      push_cast at *
      linarith

end CenterCount
#print axioms CenterCount.midpoint_margin

-- Source: CenterThreshold

namespace CenterCount

def orientedGap (pos : Bool) (z k : ℤ) : ℤ :=
  if pos then k-z else z-k

/-- Instantiates the abstract dyadic margin as an integer threshold inside
the allowed range. Either orientation uses the same geometric proof. -/
theorem legal_dyadic_threshold (pos : Bool) (B z k₁ : ℤ) (r : ℕ)
    (hz₀ : 0 ≤ z) (hz₁ : z < B) (hk₀ : 0 ≤ k₁) (hk₁ : k₁ < B)
    (hr : r = 1 ∨ r = 2 ∨ ∃ s : ℕ, 0 < s ∧ r = 4*s)
    (hfar : (r : ℝ) ≤ (orientedGap pos z k₁ : ℝ)) :
    ∃ t : ℤ, 0 < t ∧ t < B ∧
      (∀ k : ℤ, (r : ℝ) ≤ (orientedGap pos z k : ℝ) →
        (r : ℝ)/8 ≤ if pos then (k : ℝ) + 1/2 - t else (t : ℝ) - ((k : ℝ) + 1/2)) ∧
      (∀ k : ℤ, (orientedGap pos z k : ℝ) ≤ (r : ℝ)/2 →
        (r : ℝ)/8 ≤ if pos then (t : ℝ) - ((k : ℝ) + 1/2) else (k : ℝ) + 1/2 - t) := by
  obtain ⟨u, hpos, hrun, hs, hl⟩ := midpoint_margin r hr
  have hu : 0 ≤ u := by
    by_contra! h
    have h' : u ≤ -1 := by omega
    have h'' : (u : ℝ) ≤ -1 := by exact_mod_cast h'
    linarith
  cases pos
  · have htop : z-u > 0 := by
      simp only [orientedGap, Bool.false_eq_true, if_false, Int.cast_sub] at hfar
      have hk₀' : (0 : ℝ) ≤ k₁ := by exact_mod_cast hk₀
      by_contra! h
      have h' : (z : ℝ) - u ≤ 0 := by exact_mod_cast h
      linarith
    refine ⟨z-u, htop, by omega, ?_, ?_⟩
    · intro k hk
      have h := hs (z-k) hk
      simp only [Bool.false_eq_true, if_false, Int.cast_sub]
      push_cast at h
      linarith
    · intro k hk
      have h := hl (z-k) hk
      simp only [Bool.false_eq_true, if_false, Int.cast_sub]
      push_cast at h
      linarith
  · have htop : z+u+1 < B := by
      simp only [orientedGap, if_true, Int.cast_sub] at hfar
      have hk₁' : (k₁ : ℝ) + 1 ≤ B := by exact_mod_cast (show k₁+1 ≤ B by omega)
      by_contra! h
      have h' : (B : ℝ) ≤ (z : ℝ) + u + 1 := by exact_mod_cast h
      linarith
    refine ⟨z+u+1, by omega, htop, ?_, ?_⟩
    · intro k hk
      have h := hs (k-z) hk
      simp only [if_true, Int.cast_add, Int.cast_one]
      push_cast at h
      linarith
    · intro k hk
      have h := hl (k-z) hk
      simp only [if_true, Int.cast_add, Int.cast_one]
      push_cast at h
      linarith

end CenterCount
#print axioms CenterCount.legal_dyadic_threshold

-- Source: CenterMedian

namespace CenterCount

/-- A coordinate median belongs to the finite multiset of center values, with
both inclusive sides having at least half of the indices. Multiplicities
are represented by filtering the original index set, not by the image. -/
theorem finite_coordinate_median {I : Type*} (H : Finset I) (hH : H.Nonempty)
    (c : I → ℕ) :
    ∃ z ∈ H.image c,
      H.card ≤ 2 * (H.filter (fun i => c i ≤ z)).card ∧
      H.card ≤ 2 * (H.filter (fun i => z ≤ c i)).card := by
  classical
  let C := H.image c
  let A := C.filter (fun z => H.card ≤ 2 * (H.filter (fun i => c i ≤ z)).card)
  have hC : C.Nonempty := hH.image c
  let top := C.max' hC
  have htop : (H.filter (fun i => c i ≤ top)) = H := by
    ext i
    constructor
    · intro hi
      exact (Finset.mem_filter.mp hi).1
    · intro hi
      exact Finset.mem_filter.mpr ⟨hi, Finset.le_max' C (c i) (Finset.mem_image_of_mem c hi)⟩
  have hA : A.Nonempty := by
    refine ⟨top, Finset.mem_filter.mpr ⟨Finset.max'_mem C hC, ?_⟩⟩
    rw [htop]
    omega
  let z := A.min' hA
  have hz : z ∈ A := Finset.min'_mem A hA
  have hzl : H.card ≤ 2 * (H.filter (fun i => c i ≤ z)).card := (Finset.mem_filter.mp hz).2
  refine ⟨z, (Finset.mem_filter.mp hz).1, hzl, ?_⟩
  let lower := H.filter (fun i => c i < z)
  let upper := H.filter (fun i => z ≤ c i)
  change H.card ≤ 2 * upper.card
  have hpart : upper.card + lower.card = H.card := by
    have heq : H \ lower = upper := by
      ext i
      simp only [upper, lower, Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨hi, hlt⟩
        exact ⟨hi, Nat.le_of_not_gt (fun h => hlt ⟨hi,h⟩)⟩
      · rintro ⟨hi, hle⟩
        exact ⟨hi,fun h => Nat.not_lt_of_ge hle h.2⟩
    rw [← heq]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  apply le_of_not_gt
  intro hbad
  have hbig : H.card ≤ 2 * lower.card := by omega
  have hlower : lower.Nonempty := by
    apply Finset.card_pos.mp
    have := Finset.card_pos.mpr hH
    omega
  have hL : (lower.image c).Nonempty := hlower.image c
  let w := (lower.image c).max' hL
  obtain ⟨i, hi, hiw⟩ := Finset.mem_image.mp (Finset.max'_mem (lower.image c) hL)
  have hwz : w < z := by
    rw [← show c i = w from hiw]
    exact (Finset.mem_filter.mp hi).2
  have hw : w ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, hiw⟩, ?_⟩
    have hhsub : lower ⊆ H.filter (fun i => c i ≤ w) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,
        Finset.le_max' (lower.image c) (c j) (Finset.mem_image_of_mem c hj)⟩
    have := Finset.card_le_card hhsub
    omega
  exact (not_le_of_gt hwz) (Finset.min'_le A w hw)

end CenterCount
#print axioms CenterCount.finite_coordinate_median

-- Source: CenterWitnessAverage

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

theorem expectation_sum {T B : Type*} [Fintype T] (P : FiniteLaw T)
    (S : Finset B) (f : T → B → ℝ) :
    P.E (fun t => ∑ b ∈ S, f t b) = ∑ b ∈ S, P.E (fun t => f t b) := by
  simp only [FiniteLaw.E, Finset.mul_sum]
  exact Finset.sum_comm

/-- Expectation bound after fixing one witness per parent pattern.
The safe subset consists of patterns assigned a deterministic core witness. -/
theorem expected_lost_patterns {T B : Type*} [Fintype T] [DecidableEq B]
    (P : FiniteLaw T) (all core : Finset B) (hsub : core ⊆ all)
    (lost : T → B → ℝ) (ε : ℝ) (he : 0 ≤ ε)
    (h₁ : ∀ t b, b ∈ all → lost t b ≤ 1)
    (h₂ : ∀ b ∈ core, P.E (fun t => lost t b) ≤ ε) :
    P.E (fun t => ∑ b ∈ all, lost t b) ≤
      ((all.card : ℝ) - core.card) + all.card * ε := by
  classical
  rw [expectation_sum, ← Finset.sum_sdiff hsub]
  have hd : (∑ b ∈ all \ core, P.E (fun t => lost t b)) ≤ ((all \ core).card : ℝ) := by
    calc
      _ ≤ ∑ _b ∈ all \ core, (1 : ℝ) := Finset.sum_le_sum (fun b hb => by
        rw [← P.E_const 1]
        exact P.E_mono (fun t => h₁ t b (Finset.mem_sdiff.mp hb).1))
      _ = _ := by simp
  have hc : (∑ b ∈ core, P.E (fun t => lost t b)) ≤ (core.card : ℝ) * ε :=
    (Finset.sum_le_sum h₂).trans_eq (by simp)
  have hcard : ((all \ core).card : ℝ) = (all.card : ℝ) - core.card := by
    rw [Finset.card_sdiff hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  rw [hcard] at hd
  have hcardle : (core.card : ℝ) ≤ (all.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  linarith [mul_le_mul_of_nonneg_right hcardle he]

end CenterCount
#print axioms CenterCount.expectation_sum
#print axioms CenterCount.expected_lost_patterns

-- Source: CenterEnergy

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

/-- Pointwise coordinate mean minimizes squared deviation. -/
theorem pair_energy_le_twice_center_energy {I : Type*} [Fintype I]
    (P : FiniteLaw I) (x : I → ℝ) (z : ℝ) :
    P.E₂ (fun i j => (x i - x j)^2) ≤ 2 * P.E (fun i => (x i-z)^2) := by
  have heq : (fun i => (x i-z)^2) = fun i => (z-x i)^2 := by
    funext i
    ring
  rw [P.E₂_pair_sq, heq, P.E_sq_center]
  nlinarith [sq_nonneg (z-P.E x)]

/-- The same inequality after coordinate averaging. A median is suitable as
the trial center without requiring it to minimize squared deviation. -/
theorem normalized_pair_energy_le_twice_center_energy
    {I A : Type*} [Fintype I] [Fintype A]
    (P : FiniteLaw I) (x : I → A → ℝ) (z : A → ℝ) :
    P.E₂ (fun i j => (∑ a, (x i a - x j a)^2) / (Fintype.card A : ℝ)) ≤
      2 * P.E (fun i => (∑ a, (x i a-z a)^2) / (Fintype.card A : ℝ)) := by
  simp only [div_eq_mul_inv, mul_comm _ ((Fintype.card A : ℝ)⁻¹)]
  unfold FiniteLaw.E₂
  simp_rw [P.E_smul, expectation_sum]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun a _ => pair_energy_le_twice_center_energy P (fun i => x i a) (z a))

end CenterCount
#print axioms CenterCount.pair_energy_le_twice_center_energy
#print axioms CenterCount.normalized_pair_energy_le_twice_center_energy

-- Source: CenterPairEnergy

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

theorem pair_expectation_lower {I : Type*} [Fintype I]
    (Q : FiniteLaw I) (D : I → I → ℝ)
    (hI : 2 ≤ Fintype.card I) (hQ : ∀ i, Q.w i = (Fintype.card I : ℝ)⁻¹)
    (σ : ℝ) (hσ : 0 ≤ σ) (hD : ∀ i j, 0 ≤ D i j)
    (hsep : ∀ i j, i ≠ j → σ/2 ≤ D i j) :
    σ/4 ≤ Q.E₂ D := by
  classical
  have hIc : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast hI
  have hIp : (0 : ℝ) < Fintype.card I := by linarith
  unfold FiniteLaw.E₂
  rw [← Q.E_const (σ/4)]
  apply Q.E_mono
  intro i
  unfold FiniteLaw.E
  simp_rw [hQ]
  rw [← Finset.mul_sum, mul_comm, ← div_eq_mul_inv]
  apply (le_div_iff₀ hIp).mpr
  have hcnt : ((Finset.univ.erase i).card : ℝ) = (Fintype.card I : ℝ)-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card I), Nat.cast_one]
  calc
    _ ≤ ((Fintype.card I : ℝ)-1) * (σ/2) := by
      nlinarith [mul_nonneg (show 0 ≤ (Fintype.card I : ℝ)-2 by linarith) hσ]
    _ = ∑ j ∈ Finset.univ.erase i, (σ/2) := by rw [Finset.sum_const,nsmul_eq_mul,hcnt]
    _ ≤ ∑ j ∈ Finset.univ.erase i, D i j := Finset.sum_le_sum (fun j hj =>
      hsep i j (Ne.symm ((Finset.mem_erase.mp hj).1)))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun j _ _ => hD i j)

theorem median_relative_energy_lower {I A : Type*} [Fintype I] [Fintype A]
    (P : FiniteLaw I) (x : I → A → ℝ) (z : A → ℝ)
    (hI : 2 ≤ Fintype.card I) (hP : ∀ i, P.w i = (Fintype.card I : ℝ)⁻¹)
    (σ : ℝ) (hσ : 0 ≤ σ)
    (hsep : ∀ i j, i ≠ j →
      σ/2 ≤ (∑ a, (x i a - x j a)^2) / (Fintype.card A : ℝ)) :
    σ/8 ≤ P.E (fun i => (∑ a, (x i a-z a)^2) / (Fintype.card A : ℝ)) := by
  have h := pair_expectation_lower P (fun i j => (∑ a, (x i a - x j a)^2) / (Fintype.card A : ℝ))
    hI hP σ hσ (fun _ _ => by positivity) hsep
  have hh := normalized_pair_energy_le_twice_center_energy P x z
  linarith

end CenterCount
#print axioms CenterCount.pair_expectation_lower
#print axioms CenterCount.median_relative_energy_lower

-- Source: CenterTriples

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

open scoped Classical in
noncomputable def eventProb {I : Type*} [Fintype I] (P : FiniteLaw I) (a : I → Prop) : ℝ :=
  P.E (fun i => if a i then 1 else 0)

theorem eventProb_mono {I : Type*} [Fintype I] (P : FiniteLaw I) {a b : I → Prop}
    (h : ∀ i, a i → b i) : eventProb P a ≤ eventProb P b := by
  classical
  unfold eventProb
  apply P.E_mono
  intro i
  by_cases ha : a i
  · simp [ha, h i ha]
  · simp [ha]
    split <;> norm_num

theorem eventProb_nonneg {I : Type*} [Fintype I] (P : FiniteLaw I) (a : I → Prop) :
    0 ≤ eventProb P a := by
  classical
  exact P.E_nonneg (fun i => by split <;> norm_num)

def gapAt {I : Type*} {m B : ℕ} (c : I → Fin m → Fin B) (z : Fin m → Fin B)
    (i : Fin m) (ω : Bool) (h : I) : ℤ :=
  orientedGap ω (z i).val (c h i).val

noncomputable def farMass {I : Type*} [Fintype I] {m B : ℕ}
    (P : FiniteLaw I) (c : I → Fin m → Fin B) (z : Fin m → Fin B)
    (i : Fin m) (ω : Bool) (r : ℕ) : ℝ :=
  eventProb P (fun h => (2 : ℝ)^r ≤ (gapAt c z i ω h : ℝ))

noncomputable def middleMass {I : Type*} [Fintype I] {m B : ℕ}
    (P : FiniteLaw I) (c : I → Fin m → Fin B) (z : Fin m → Fin B)
    (i : Fin m) (ω : Bool) (r : ℕ) : ℝ :=
  eventProb P (fun h => (2 : ℝ)^r/2 < (gapAt c z i ω h : ℝ))

noncomputable def errorMass {I : Type*} [Fintype I] {m : ℕ}
    (P : FiniteLaw I) (e : I → Fin m → ℝ) (i : Fin m) (r : ℕ) : ℝ :=
  eventProb P (fun h => (2 : ℝ)^r/16 < e h i)

theorem triple_far_le_middle {I : Type*} [Fintype I] {m B : ℕ}
    (P : FiniteLaw I) (c : I → Fin m → Fin B) (z : Fin m → Fin B)
    (i : Fin m) (ω : Bool) (r : ℕ) :
    farMass P c z i ω r ≤ middleMass P c z i ω r := by
  apply eventProb_mono
  intro h hh
  have hpos : 0 < (2 : ℝ)^r := by positivity
  linarith

theorem triple_first_level {I : Type*} [Fintype I] {m B : ℕ}
    (P : FiniteLaw I) (c : I → Fin m → Fin B) (z : Fin m → Fin B)
    (i : Fin m) (ω : Bool) :
    middleMass P c z i ω 0 ≤ farMass P c z i ω 0 := by
  apply eventProb_mono
  intro h hh
  norm_num at hh ⊢
  by_contra! hx
  have hx' : gapAt c z i ω h < 1 := by exact_mod_cast hx
  have hx'' : gapAt c z i ω h ≤ 0 := by omega
  have hcast : (gapAt c z i ω h : ℝ) ≤ 0 := by exact_mod_cast hx''
  linarith

theorem triple_tail_shift {I : Type*} [Fintype I] {m B : ℕ}
    (P : FiniteLaw I) (c : I → Fin m → Fin B) (z : Fin m → Fin B)
    (i : Fin m) (ω : Bool) (r : ℕ) :
    middleMass P c z i ω (r+1) ≤ farMass P c z i ω r := by
  apply eventProb_mono
  intro h hh
  rw [pow_succ] at hh
  linarith

theorem triple_weighted_middle_bound {I : Type*} [Fintype I] {m B : ℕ}
    (P : FiniteLaw I) (c : I → Fin m → Fin B) (z : Fin m → Fin B)
    (i : Fin m) (ω : Bool) (n : ℕ) :
    (∑ r ∈ Finset.range (n+1), ((2 : ℝ)^r)^2 * middleMass P c z i ω r) ≤
      5 * ∑ r ∈ Finset.range (n+1), ((2 : ℝ)^r)^2 * farMass P c z i ω r := by
  exact dyadic_tails_shift n _ _ (fun _ => eventProb_nonneg _ _)
    (triple_first_level P c z i ω) (triple_tail_shift P c z i ω)

end CenterCount
#print axioms CenterCount.eventProb_mono
#print axioms CenterCount.triple_far_le_middle
#print axioms CenterCount.triple_first_level
#print axioms CenterCount.triple_tail_shift
#print axioms CenterCount.triple_weighted_middle_bound

namespace CenterCount

theorem two_direction_displacement_capture (n : ℕ) (D : ℤ) (hD : D.natAbs < 2^(n+1)) :
    (D : ℝ)^2 / 4 ≤ ∑ j ∈ Finset.range (n+1), ((2 : ℝ)^j)^2 *
      ((if (2 : ℝ)^j ≤ (D : ℝ) then 1 else 0) +
       if (2 : ℝ)^j ≤ -(D : ℝ) then 1 else 0) := by
  classical
  have h := dyadic_displacement_capture n D.natAbs hD
  rw [Int.cast_natAbs, Int.cast_abs, sq_abs, Finset.sum_filter] at h
  refine h.trans (Finset.sum_le_sum (fun j hj => ?_))
  by_cases hp : 2^j ≤ D.natAbs
  · rw [if_pos hp]
    have ht : (2:ℝ)^j ≤ (D.natAbs : ℝ) := by exact_mod_cast hp
    rw [Int.cast_natAbs, Int.cast_abs] at ht
    by_cases hD' : (0 : ℝ) ≤ D
    · rw [abs_of_nonneg hD'] at ht
      rw [if_pos ht]
      split <;> nlinarith [sq_nonneg ((2 : ℝ)^j)]
    · rw [abs_of_neg (lt_of_not_ge hD')] at ht
      rw [if_pos ht]
      split <;> nlinarith [sq_nonneg ((2 : ℝ)^j)]
  · rw [if_neg hp]
    positivity

end CenterCount
#print axioms CenterCount.two_direction_displacement_capture

-- Source: CenterMedianSigns

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

open scoped Classical in
theorem uniform_event_card {I : Type*} [Fintype I] (P : FiniteLaw I)
    (hP : ∀ i, P.w i = (Fintype.card I : ℝ)⁻¹) (a : I → Prop) :
    eventProb P a = ((Finset.univ.filter a).card : ℝ)/(Fintype.card I : ℝ) := by
  classical
  unfold eventProb FiniteLaw.E
  simp_rw [hP]
  rw [← Finset.mul_sum, ← Finset.sum_filter]
  simp [div_eq_mul_inv, mul_comm]

theorem coordinate_median_vector {I : Type*} [Fintype I] {m B : ℕ}
    (hI : 0 < Fintype.card I) (c : I → Fin m → Fin B) :
    ∃ z : Fin m → Fin B, ∀ i,
      Fintype.card I ≤ 2*(Finset.univ.filter (fun h => (c h i).val ≤ (z i).val)).card ∧
      Fintype.card I ≤ 2*(Finset.univ.filter (fun h => (z i).val ≤ (c h i).val)).card := by
  classical
  have hE (i : Fin m) :
      ∃ z : Fin B,
        Fintype.card I ≤ 2*(Finset.univ.filter (fun h => (c h i).val ≤ z.val)).card ∧
        Fintype.card I ≤ 2*(Finset.univ.filter (fun h => z.val ≤ (c h i).val)).card := by
    have hU : (Finset.univ : Finset I).Nonempty := Finset.card_pos.mp (by simpa using hI)
    obtain ⟨z,hz,h₀,h₁⟩ := finite_coordinate_median Finset.univ hU (fun h => (c h i).val)
    obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨c h i, by simpa using h₀, by simpa using h₁⟩
  choose z hz using hE
  exact ⟨z,hz⟩

theorem middle_masses_at_most_half {I : Type*} [Fintype I] {m B : ℕ}
    (P : FiniteLaw I) (hP : ∀ h, P.w h = (Fintype.card I : ℝ)⁻¹)
    (hI : 0 < Fintype.card I) (c : I → Fin m → Fin B) (z : Fin m → Fin B)
    (hmed : ∀ i,
      Fintype.card I ≤ 2*(Finset.univ.filter (fun h => (c h i).val ≤ (z i).val)).card ∧
      Fintype.card I ≤ 2*(Finset.univ.filter (fun h => (z i).val ≤ (c h i).val)).card)
    (i : Fin m) (ω : Bool) (r : ℕ) :
    middleMass P c z i ω r ≤ 1/2 := by
  classical
  have hpos : (0 : ℝ) < (2 : ℝ)^r/2 := by positivity
  have hcard (a : I → Prop)
      (ha : Fintype.card I ≤ 2*(Finset.univ.filter (fun h => ¬ a h)).card) :
      eventProb P a ≤ 1/2 := by
    rw [uniform_event_card P hP]
    apply (div_le_iff₀ (show (0 : ℝ) < Fintype.card I by exact_mod_cast hI)).mpr
    have hsum : ((Finset.univ.filter a).card : ℝ) + (Finset.univ.filter (fun h => ¬ a h)).card =
        Fintype.card I := by
      have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset I) a (fun _ => (1 : ℝ))
      simpa using h
    have ha' : (Fintype.card I : ℝ) ≤ 2*(Finset.univ.filter (fun h => ¬ a h)).card := by exact_mod_cast ha
    nlinarith only [hsum,ha']
  cases ω
  · refine (eventProb_mono P (b := fun h => (c h i).val < (z i).val) ?_).trans
      (hcard _ (by simpa only [not_lt] using (hmed i).2))
    intro h hh
    have hh' : ((c h i).val : ℝ) < (z i).val := by
      simp [gapAt,orientedGap] at hh
      linarith
    exact_mod_cast hh'
  · refine (eventProb_mono P (b := fun h => (z i).val < (c h i).val) ?_).trans
      (hcard _ (by simpa only [not_lt] using (hmed i).1))
    intro h hh
    have hh' : ((z i).val : ℝ) < (c h i).val := by
      simp [gapAt,orientedGap] at hh
      linarith
    exact_mod_cast hh'

end CenterCount
#print axioms CenterCount.uniform_event_card
#print axioms CenterCount.coordinate_median_vector
#print axioms CenterCount.middle_masses_at_most_half

-- Source: CenterTripleGeometry

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

theorem triple_weighted_far_energy
    {I : Type*} [Fintype I] {m B : ℕ}
    (P : FiniteLaw I) (c : I → Fin m → Fin B) (z : Fin m → Fin B)
    (n : ℕ) (hn : B < 2^(n+1)) :
    P.E (fun h => (∑ i, (centerVal (c h) i - centerVal z i)^2)/(m : ℝ)) / 4 ≤
      (∑ i, ∑ r ∈ Finset.range (n+1), ((2 : ℝ)^r)^2 *
        (farMass P c z i true r + farMass P c z i false r)) / (m : ℝ) := by
  classical
  have hl (i : Fin m) (h : I) :
      (centerVal (c h) i-centerVal z i)^2/4 ≤
        ∑ r ∈ Finset.range (n+1), ((2 : ℝ)^r)^2 *
          ((if (2 : ℝ)^r ≤ (gapAt c z i true h : ℝ) then 1 else 0) +
           if (2 : ℝ)^r ≤ (gapAt c z i false h : ℝ) then 1 else 0) := by
    let D : ℤ := ((c h i).val : ℤ) - (z i).val
    have hD : D.natAbs ≤ B := by
      have hc : ((c h i).val : ℝ) ≤ B := by exact_mod_cast (c h i).isLt.le
      have hz : ((z i).val : ℝ) ≤ B := by exact_mod_cast (z i).isLt.le
      have hp : (0 : ℝ) ≤ (c h i).val := by positivity
      have hp' : (0 : ℝ) ≤ (z i).val := by positivity
      have ha : (D.natAbs : ℝ) ≤ B := by
        rw [Nat.cast_natAbs]
        dsimp [D]
        push_cast
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      exact_mod_cast ha
    have ht := two_direction_displacement_capture n D (hD.trans_lt hn)
    have h₀ : (D : ℝ) = centerVal (c h) i - centerVal z i := by
      unfold D centerVal
      push_cast
      ring
    have h₁ : (gapAt c z i true h : ℝ) = (D : ℝ) := rfl
    have h₂ : (gapAt c z i false h : ℝ) = -(D : ℝ) := by
      unfold gapAt orientedGap D
      simp only [Bool.false_eq_true, if_false, Int.cast_sub, Int.cast_natCast]
      ring
    simpa only [h₁,h₂,h₀] using ht
  have hh (i : Fin m) :
      P.E (fun h => (centerVal (c h) i - centerVal z i)^2/4) ≤
        ∑ r ∈ Finset.range (n+1), ((2 : ℝ)^r)^2 *
          (farMass P c z i true r + farMass P c z i false r) := by
    have h := P.E_mono (hl i)
    simp only [expectation_sum] at h
    simp_rw [P.E_smul, P.E_add] at h
    exact h
  have hsum : (∑ i, P.E (fun h => (centerVal (c h) i-centerVal z i)^2/4)) ≤
      ∑ i, ∑ r ∈ Finset.range (n+1), ((2 : ℝ)^r)^2 *
          (farMass P c z i true r + farMass P c z i false r) :=
    Finset.sum_le_sum (fun i _ => hh i)
  have hsum' := div_le_div_of_nonneg_right hsum (show 0 ≤ (m : ℝ) by positivity)
  have hL : (∑ i, P.E (fun h => (centerVal (c h) i-centerVal z i)^2/4)) / (m : ℝ) =
      P.E (fun h => (∑ i, (centerVal (c h) i-centerVal z i)^2)/(m : ℝ)) / 4 := by
    simp only [div_eq_mul_inv]
    simp_rw [mul_comm _ ((4 : ℝ)⁻¹), P.E_smul, ← Finset.mul_sum]
    rw [← expectation_sum]
    have he : (fun h => (∑ i, (centerVal (c h) i-centerVal z i)^2)*(m : ℝ)⁻¹) =
        (fun h => (m : ℝ)⁻¹ * (∑ i, (centerVal (c h) i-centerVal z i)^2)) := by
      funext h
      ring
    rw [he, P.E_smul]
    ring
  rwa [hL] at hsum'

end CenterCount
#print axioms CenterCount.triple_weighted_far_energy

namespace CenterCount
open CriticalEntropy

theorem triple_weighted_error_energy
    {I : Type*} [Fintype I] {m : ℕ}
    (P : FiniteLaw I) (e : I → Fin m → ℝ) (n : ℕ)
    (he : ∀ h i, 0 ≤ e h i) {δ σ : ℝ}
    (hmean : ∀ h, (∑ i, (e h i)^2)/(m : ℝ) ≤ δ*σ) :
    (∑ i, 2*∑ r ∈ Finset.range n, ((2 : ℝ)^r)^2 * errorMass P e i r)/(m : ℝ) ≤
      (2048/3)*δ*σ := by
  classical
  have hp (h : I) (i : Fin m) :
      2*(∑ r ∈ Finset.range n, ((2 : ℝ)^r)^2 *
        (if (2 : ℝ)^r/16 < e h i then 1 else 0)) ≤ (2048/3)*(e h i)^2 := by
    have hh := error_profile_dyadic_sum n (e h i) (he h i)
    rw [Finset.sum_filter] at hh
    convert hh using 2
    apply Finset.sum_congr rfl
    intro j _
    have heq : ((2 : ℝ)^j/16 < e h i) ↔ ((2 : ℝ)^j < 16*e h i) := by
      rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 16), mul_comm]
    by_cases hb : (2 : ℝ)^j/16 < e h i
    · simp [hb,heq.mp hb]
    · have hneg : ¬ (2 : ℝ)^j < 16*e h i := fun h' => hb (heq.mpr h')
      simp [hb,hneg]
  have hi (i : Fin m) :
      2*(∑ r ∈ Finset.range n, ((2 : ℝ)^r)^2 * errorMass P e i r) ≤
      (2048/3)*P.E (fun h => (e h i)^2) := by
    have hh := P.E_mono (fun h => hp h i)
    rw [P.E_smul,P.E_smul, expectation_sum] at hh
    simp_rw [P.E_smul] at hh
    exact hh
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hi i)
  have hEq : (∑ i, (2048/3 : ℝ)*P.E (fun h => (e h i)^2)) =
      (2048/3 : ℝ)*P.E (fun h => ∑ i, (e h i)^2) := by
    rw [← Finset.mul_sum, ← expectation_sum]
  rw [hEq] at h
  have h' := div_le_div_of_nonneg_right h (show 0 ≤ (m : ℝ) by positivity)
  refine h'.trans ?_
  rw [mul_div_assoc]
  have havg : P.E (fun h => ∑ i, (e h i)^2)/(m : ℝ) ≤ δ*σ := by
    rw [div_eq_mul_inv, mul_comm, ← P.E_smul, ← P.E_const (δ*σ)]
    apply P.E_mono
    intro h
    simpa only [div_eq_mul_inv,mul_comm] using hmean h
  exact (mul_le_mul_of_nonneg_left havg (by norm_num)).trans_eq (by ring)

end CenterCount
#print axioms CenterCount.triple_weighted_error_energy

-- Source: CenterWeightedTriples

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

abbrev Triple (m : ℕ) := Fin m × Bool × ℕ

def tripleSet (m n : ℕ) : Finset (Triple m) :=
  Finset.univ.product (Finset.univ.product (Finset.range n))

noncomputable def tripleWeight {m : ℕ} (j : Triple m) : ℝ := ((2 : ℝ)^j.2.2)^2/(m : ℝ)

theorem sum_triple_weight {m n : ℕ} (f : Triple m → ℝ) :
    (∑ j ∈ tripleSet m n, tripleWeight j*f j) =
      (∑ i, ∑ r ∈ Finset.range n, ((2 : ℝ)^r)^2*(f (i,true,r)+f (i,false,r)))/(m : ℝ) := by
  classical
  unfold tripleSet tripleWeight
  simp only [Finset.product_eq_sprod]
  rw [Finset.sum_product]
  simp_rw [Finset.sum_product_right, Fintype.sum_bool]
  simp_rw [div_eq_mul_inv]
  have hEq (i : Fin m) (r : ℕ) :
      ((2 : ℝ)^r)^2*(f (i,true,r)+f (i,false,r))*(m : ℝ)⁻¹ =
      (((2 : ℝ)^r)^2*(m : ℝ)⁻¹)*f (i,true,r) +
      (((2 : ℝ)^r)^2*(m : ℝ)⁻¹)*f (i,false,r) := by ring
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro r _
  rw [hEq]

/-- The three weighted dyadic estimates for one actual family of centers
on a previously accepted table. -/
theorem weighted_triple_estimates {I : Type*} [Fintype I] {m B : ℕ}
    (P : FiniteLaw I) (c : I → Fin m → Fin B) (z : Fin m → Fin B)
    (e : I → Fin m → ℝ) (n : ℕ) (hn : B < 2^(n+1))
    (σ δ : ℝ) (hσ : 0 ≤ σ) (hI : 2 ≤ Fintype.card I)
    (hP : ∀ i, P.w i = (Fintype.card I : ℝ)⁻¹)
    (hsep : ∀ h g, h ≠ g → σ/2 ≤
      (∑ i, (centerVal (c h) i - centerVal (c g) i)^2)/(m : ℝ))
    (he : ∀ h i, 0 ≤ e h i)
    (hmean : ∀ h, (∑ i, (e h i)^2)/(m : ℝ) ≤ δ*σ) :
    let p (j : Triple m) := farMass P c z j.1 j.2.1 j.2.2
    let a (j : Triple m) := middleMass P c z j.1 j.2.1 j.2.2
    let b (j : Triple m) := errorMass P e j.1 j.2.2
    σ/32 ≤ (∑ j ∈ tripleSet m (n+1), tripleWeight j*p j) ∧
      (∑ j ∈ tripleSet m (n+1), tripleWeight j*a j) ≤
        5*(∑ j ∈ tripleSet m (n+1), tripleWeight j*p j) ∧
      (∑ j ∈ tripleSet m (n+1), tripleWeight j*b j) ≤ (2048/3)*δ*σ := by
  classical
  dsimp only
  simp only [sum_triple_weight]
  have hVar := median_relative_energy_lower P (fun h i => centerVal (c h) i)
    (centerVal z) hI hP σ hσ (by simpa using hsep)
  simp only [Fintype.card_fin] at hVar
  have hFar := triple_weighted_far_energy P c z n hn
  refine ⟨by linarith, ?_, ?_⟩
  · have hh (i : Fin m) := add_le_add (triple_weighted_middle_bound P c z i true n)
      (triple_weighted_middle_bound P c z i false n)
    have hh' := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hh i)
    simp_rw [← mul_add, ← Finset.sum_add_distrib, ← mul_add] at hh'
    rw [← Finset.mul_sum] at hh'
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hh' (show 0 ≤ (m:ℝ) by positivity)
  · have hErr := triple_weighted_error_energy P e (n+1) he hmean
    refine le_trans ?_ hErr
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    exact le_of_eq (by ring)

end CenterCount
#print axioms CenterCount.sum_triple_weight
#print axioms CenterCount.weighted_triple_estimates

-- Source: CenterTableProfiles

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

/-- Transfer the original ambient sign-stability profiles to the selected
table without changing the events or their probabilities. -/
theorem table_error_profiles
    {Row I : Type*} [Fintype Row] {m N B : ℕ}
    (table : Fin N → Fin m) (x : Row → Fin m → ℕ)
    (c : I → Fin m → Fin B) (P : I → FiniteLaw Row)
    (e : I → Finset Row → Fin m → ℝ) (k : ℕ) (δ₀ δ σ cut : ℝ)
    (hgood : IsGoodTable table x c P e k δ σ)
    (hcut : cut ≤ ((8 : ℝ)^(2*k))⁻¹)
    (hAmbient : ∀ (h : I) (E : Finset Row),
      (∃ T : Finset (Test m B × Bool), signedEvent x T = E) →
      cut ≤ weightMass (P h) E → IsErrorProfile x (c h) (P h) E δ₀ σ (e h E)) :
    ∀ (h : I) (S : Finset (Test N B × Bool)), S.card ≤ 2*k →
      let E := signedEvent (fun r => x r ∘ table) S
      ((8 : ℝ)^(2*k))⁻¹ ≤ weightMass (P h) E →
      IsErrorProfile (fun r => x r ∘ table) (c h ∘ table) (P h)
        E δ σ (e h E ∘ table) := by
  classical
  intro h S hS
  dsimp only
  let E := signedEvent (fun r => x r ∘ table) S
  intro hE
  have hA := hAmbient h E ⟨S.image (signedTestToAmbient table),(table_event_projection table x S).symm⟩
    (hcut.trans hE)
  refine ⟨fun i => hA.1 (table i), hgood.2 h S hS hE,?_⟩
  intro j hj
  let j₀ := testToAmbient table j
  have hh : e h E j₀.1 < |centerVal (c h) j₀.1 - (j₀.2.val.val : ℝ)| := hj
  have ha := hA.2.2 j₀ hh
  let sg := decide ((j.2.val.val : ℝ) < centerVal (c h ∘ table) j.1)
  have ht : signedEvent (fun r => x r ∘ table) {(j,sg)} = signedEvent x {(j₀,sg)} := by
    simpa [j₀,signedTestToAmbient] using (table_event_projection table x {(j,sg)})
  change weightMass (P h) (E ∩ signedEvent (fun r => x r ∘ table) {(j,sg)}) ≥ weightMass (P h) E / 8
  rw [ht]
  exact ha

end CenterCount
#print axioms CenterCount.table_error_profiles

-- Source: CenterProbabilityBuckets

namespace CenterCount

/-- All positive retained masses p≤1/2 have an exact dyadic bucket, with
the source's closed lower and open upper endpoints. -/
theorem probability_bucket {p : ℝ} (hp : 0 < p) (hhalf : p ≤ 1/2) :
    ∃ n : ℕ, 1 ≤ n ∧ (1 : ℝ)/2^n ≤ p ∧ p < 2*((1 : ℝ)/2^n) := by
  classical
  have hgrow : ∀ n : ℕ, (n : ℝ)+1 ≤ (2 : ℝ)^n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]
      push_cast
      have hn : 0 ≤ (n : ℝ) := by positivity
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1/p)
  have hE : ∃ j : ℕ, 1 ≤ (2 : ℝ)^j * p := by
    refine ⟨n,?_⟩
    have hNp := (div_lt_iff₀ hp).mp hn
    have h₁ := mul_le_mul_of_nonneg_right (hgrow n) hp.le
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) hp.le]
  let j := Nat.find hE
  have hj : 1 ≤ (2 : ℝ)^j * p := Nat.find_spec hE
  have hj₀ : j ≠ 0 := by
    intro he
    rw [he, pow_zero, one_mul] at hj
    linarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj₀
  have hmj : m < j := by omega
  have hprev : (2 : ℝ)^m * p < 1 := lt_of_not_ge (Nat.find_min hE hmj)
  have hj2 : p * (2 : ℝ)^j < 2 := by
    rw [hm, pow_succ]
    linarith
  refine ⟨j, by omega, ?_, ?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^j)).mpr
    simpa [mul_comm] using hj
  · rw [← mul_div_assoc, mul_one]
    exact (lt_div_iff₀ (by positivity)).mpr hj2

end CenterCount
#print axioms CenterCount.probability_bucket

-- Source: CenterBuckets

open scoped BigOperators
namespace CenterCount

/-- A finite weighted dyadic sum cannot exceed the common cap for every
bucket times the sum of the geometric weights. The factorization used in
the application is t = t^α * t^(1-α). -/
theorem exists_heavy_bucket {J : Type*} (S : Finset J) (W a b : J → ℝ)
    (h₀ : ∀ j ∈ S, 0 ≤ b j) {C : ℝ}
    (h : C * (∑ j ∈ S, b j) < ∑ j ∈ S, W j * (a j * b j)) :
    ∃ j ∈ S, C < W j * a j := by
  by_contra! H
  have hh : (∑ j ∈ S, W j * (a j * b j)) ≤ ∑ j ∈ S, C * b j := by
    apply Finset.sum_le_sum
    intro j hj
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (H j hj) (h₀ j hj)
  rw [← Finset.mul_sum] at hh
  exact (not_lt_of_ge hh) h

/-- The discarded triples cost at most the weighted a/A and 4b sums.
This is the simultaneous two-exception bound in the bucket selection. -/
theorem retained_triple_mass {J : Type*} (S : Finset J) (w p a b : J → ℝ)
    (A : ℝ) (hA : 0 < A)
    (hw : ∀ j ∈ S, 0 ≤ w j) (hp : ∀ j ∈ S, 0 ≤ p j)
    (ha : ∀ j ∈ S, 0 ≤ a j) (hb : ∀ j ∈ S, 0 ≤ b j)
    (ha' : (∑ j ∈ S, w j * (a j / A)) ≤ (∑ j ∈ S, w j * p j) / 4)
    (hb' : (∑ j ∈ S, w j * (4 * b j)) ≤ (∑ j ∈ S, w j * p j) / 4) :
    (∑ j ∈ S, w j * p j) / 2 ≤
      ∑ j ∈ S.filter (fun j => 0 < p j ∧ a j ≤ A * p j ∧ b j ≤ p j / 4), w j * p j := by
  classical
  let good := fun j => 0 < p j ∧ a j ≤ A * p j ∧ b j ≤ p j / 4
  have hpt : ∀ j ∈ S, w j * p j ≤
      (if good j then w j * p j else 0) + w j * (a j / A) + w j * (4 * b j) := by
    intro j hj
    have ha₀ : 0 ≤ w j * (a j / A) := mul_nonneg (hw j hj) (div_nonneg (ha j hj) hA.le)
    have hb₀ : 0 ≤ w j * (4 * b j) := mul_nonneg (hw j hj) (by linarith [hb j hj])
    by_cases hgood : good j
    · rw [if_pos hgood]
      linarith
    · rw [if_neg hgood]
      change ¬ (0 < p j ∧ a j ≤ A * p j ∧ b j ≤ p j / 4) at hgood
      push_neg at hgood
      by_cases hp₀ : 0 < p j
      · by_cases ha₁ : a j ≤ A * p j
        · have h := hgood hp₀ ha₁
          have h' := mul_le_mul_of_nonneg_left (show p j ≤ 4*b j by linarith) (hw j hj)
          linarith
        · have h : p j ≤ a j / A := (le_div_iff₀ hA).mpr (by linarith [lt_of_not_ge ha₁])
          linarith [mul_le_mul_of_nonneg_left h (hw j hj)]
      · have hp' : p j = 0 := le_antisymm (not_lt.mp hp₀) (hp j hj)
        rw [hp', mul_zero]
        linarith
  have hh := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter] at hh
  change (∑ j ∈ S, w j * p j) ≤
    (∑ j ∈ S.filter good, w j * p j) +
      (∑ j ∈ S, w j * (a j / A)) + (∑ j ∈ S, w j * (4 * b j)) at hh
  linarith

end CenterCount
#print axioms CenterCount.exists_heavy_bucket
#print axioms CenterCount.retained_triple_mass

-- Source: CenterHeavyBucket

open scoped BigOperators
namespace CenterCount

noncomputable def bucketT (j : ℕ) : ℝ := 1/(2 : ℝ)^j

theorem bucket_pos (j : ℕ) : 0 < bucketT j := by unfold bucketT; positivity

theorem bucket_power_decompose (j : ℕ) (α : ℝ) :
    posPow (bucketT j) α * posPow (bucketT j) (1-α) = bucketT j := by
  unfold posPow
  rw [← Real.exp_add, show α*Real.log (bucketT j)+(1-α)*Real.log (bucketT j) =
    Real.log (bucketT j) by ring, Real.exp_log (bucket_pos j)]

theorem bucket_geom_bound (S : Finset ℕ) {α : ℝ} (hα : α ≤ 1/4) :
    (∑ j ∈ S, posPow (bucketT j) (1-α)) ≤ (1-Real.exp (-(3/4)*Real.log 2))⁻¹ := by
  classical
  let r := Real.exp (-(3/4)*Real.log 2)
  have hr₀ : 0 ≤ r := Real.exp_nonneg _
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hp (j : ℕ) : posPow (bucketT j) (1-α) ≤ r^j := by
    unfold posPow bucketT r
    rw [Real.log_div (by norm_num) (by positivity : (2:ℝ)^j ≠ 0), Real.log_one, zero_sub,
      Real.log_pow, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hA := mul_le_mul_of_nonneg_left (show (3/4:ℝ) ≤ 1-α by linarith)
      (show 0 ≤ (j : ℝ)*Real.log 2 by positivity)
    nlinarith only [hA]
  refine (Finset.sum_le_sum (fun j _ => hp j)).trans ?_
  by_cases hS : S.Nonempty
  · let M := S.max' hS + 1
    have hSub : S ⊆ Finset.range M := by
      intro j hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S j hj))
    refine (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun j _ _ => pow_nonneg hr₀ j)).trans ?_
    have hgeom : (∑ j ∈ Finset.range M, r^j) * (1-r) = 1-r^M := by
      have hh := geom_sum_mul r M
      nlinarith only [hh]
    change (∑ j ∈ Finset.range M, r^j) ≤ (1-r)⁻¹
    rw [← one_div]
    apply (le_div_iff₀ (sub_pos.mpr hr₁)).mpr
    linarith [pow_nonneg hr₀ M]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
    exact inv_nonneg.mpr (sub_nonneg.mpr hr₁.le)

theorem select_weighted_bucket {J : Type*}
    (S : Finset J) (w p : J → ℝ) {α G : ℝ} (hα : α ≤ 1/4)
    (hG : 0 < G) (hweight : ∀ j ∈ S, 0 ≤ w j)
    (hp : ∀ j ∈ S, 0 < p j ∧ p j ≤ 1/2)
    (hMass : G ≤ ∑ j ∈ S, w j * p j) :
    ∃ b : J → ℕ, (∀ j ∈ S, 1 ≤ b j ∧ bucketT (b j) ≤ p j ∧ p j < 2*bucketT (b j)) ∧
      ∃ n ∈ S.image b,
        G * (1-Real.exp (-(3/4)*Real.log 2)) / 4 <
          (∑ j ∈ S.filter (fun j => b j = n), w j) * posPow (bucketT n) α := by
  classical
  let b (j : J) := if hj : j ∈ S then Classical.choose (probability_bucket (hp j hj).1 (hp j hj).2) else 0
  have hb (j) (hj : j ∈ S) : 1 ≤ b j ∧ bucketT (b j) ≤ p j ∧ p j < 2*bucketT (b j) := by
    simpa [b,hj,bucketT] using Classical.choose_spec (probability_bucket (hp j hj).1 (hp j hj).2)
  let K := S.image b
  let W (n : ℕ) := ∑ j ∈ S.filter (fun j => b j = n), w j
  have hsum : G/2 ≤ ∑ n ∈ K, W n * bucketT n := by
    have hpt := Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hb j hj).2.2.le (hweight j hj))
    have hEquiv : (∑ j ∈ S, w j*(2*bucketT (b j))) = 2*∑ n ∈ K, W n * bucketT n := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := K) (fun j hj => Finset.mem_image.mpr ⟨j,hj,rfl⟩)]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      unfold W
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
      ring
    rw [hEquiv] at hpt
    linarith
  let d := 1-Real.exp (-(3/4)*Real.log 2)
  have hd : 0 < d := by
    dsimp [d]
    have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith [Real.exp_lt_one_iff.mpr (show -(3/4:ℝ)*Real.log 2 < 0 by linarith)]
  let c := G*d/4
  have hc : 0 < c := by dsimp [c]; positivity
  have hh := bucket_geom_bound K hα
  change (∑ n ∈ K, posPow (bucketT n) (1-α)) ≤ d⁻¹ at hh
  have hleft := mul_le_mul_of_nonneg_left hh hc.le
  have hcle : c*d⁻¹ = G/4 := by
    dsimp [c]
    field_simp
    <;> ring
  rw [hcle] at hleft
  have hright : ∑ n ∈ K, W n * (posPow (bucketT n) α * posPow (bucketT n) (1-α)) =
      ∑ n ∈ K, W n * bucketT n := by
    exact Finset.sum_congr rfl (fun n _ => by rw [bucket_power_decompose])
  have hgood := exists_heavy_bucket K W (fun n => posPow (bucketT n) α)
    (fun n => posPow (bucketT n) (1-α))
    (fun _ _ => by unfold posPow; positivity)
    (C := c) (by rw [hright]; linarith)
  exact ⟨b,hb,hgood⟩

end CenterCount
#print axioms CenterCount.bucket_geom_bound
#print axioms CenterCount.select_weighted_bucket

-- Source: CenterRetained

open scoped BigOperators
namespace CenterCount

/-- A heavy bucket survives the two exceptional weighted sets. The inputs
are precisely the three weighted median/dyadic sums, and all constants
here remain independent of the state size. -/
theorem retained_heavy_bucket {J : Type*} (S : Finset J) (w p a b : J → ℝ)
    (A C₁ δ σ α : ℝ)
    (hA : 20 ≤ A) (hα : α ≤ 1/4) (hσ : 0 < σ)
    (hw : ∀ j ∈ S, 0 ≤ w j) (hp : ∀ j ∈ S, 0 ≤ p j ∧ p j ≤ a j)
    (ha : ∀ j ∈ S, a j ≤ 1/2) (hb : ∀ j ∈ S, 0 ≤ b j)
    (hfar : σ/32 ≤ ∑ j ∈ S, w j * p j)
    (hmid : (∑ j ∈ S, w j * a j) ≤ 5 * ∑ j ∈ S, w j * p j)
    (herr : (∑ j ∈ S, w j * b j) ≤ C₁*δ*σ)
    (hδ : 4*C₁*δ ≤ 1/128) :
    let R := S.filter (fun j => 0 < p j ∧ a j ≤ A*p j ∧ b j ≤ p j/4)
    ∃ g : J → ℕ, (∀ j ∈ R, 1 ≤ g j ∧ bucketT (g j) ≤ p j ∧ p j < 2*bucketT (g j)) ∧
      ∃ t ∈ R.image g,
        σ * (1-Real.exp (-(3/4)*Real.log 2))/256 <
          (∑ j ∈ R.filter (fun j => g j = t), w j)*posPow (bucketT t) α := by
  classical
  let R := S.filter (fun j => 0 < p j ∧ a j ≤ A*p j ∧ b j ≤ p j/4)
  have hAp : 0 < A := by linarith
  have ha₀ : ∀ j ∈ S, 0 ≤ a j := fun j hj => (hp j hj).1.trans (hp j hj).2
  have hAm : (∑ j ∈ S, w j * (a j/A)) ≤ (∑ j ∈ S, w j * p j)/4 := by
    simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    apply (mul_le_mul_right (show 0 < A by linarith)).mp
    rw [mul_assoc, inv_mul_cancel₀ hAp.ne', mul_one]
    have hpos : 0 ≤ (∑ j ∈ S, w j * p j) :=
      Finset.sum_nonneg (fun j hj => mul_nonneg (hw j hj) (hp j hj).1)
    have hh : 0 ≤ ((∑ j ∈ S, w j * p j) * (4 : ℝ)⁻¹) * (A-20) := by
      have ha' : 0 ≤ A-20 := by linarith
      positivity
    nlinarith only [hmid,hh]
  have hEm : (∑ j ∈ S, w j * (4*b j)) ≤ (∑ j ∈ S, w j * p j)/4 := by
    have heq : (∑ j ∈ S, w j * (4*b j)) = 4*∑ j ∈ S, w j * b j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq]
    have hh := mul_le_mul_of_nonneg_right hδ hσ.le
    nlinarith only [herr,hh,hfar]
  have hR := retained_triple_mass S w p a b A hAp hw (fun j hj => (hp j hj).1) ha₀ hb hAm hEm
  change (∑ j ∈ S, w j * p j)/2 ≤ ∑ j ∈ R, w j * p j at hR
  have hRmass : σ/64 ≤ ∑ j ∈ R, w j * p j := by linarith
  have hRsub : R ⊆ S := Finset.filter_subset _ _
  obtain ⟨g,hg,t,ht,hWt⟩ := select_weighted_bucket R w p hα (by linarith : 0 < σ/64)
      (fun j hj => hw j (hRsub hj))
      (fun j hj => ⟨(Finset.mem_filter.mp hj).2.1,(hp j (hRsub hj)).2.trans (ha j (hRsub hj))⟩) hRmass
  exact ⟨g,hg,t,ht,by convert hWt using 1 <;> ring⟩

end CenterCount
#print axioms CenterCount.retained_heavy_bucket

-- Source: CenterGeometricBucket

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

theorem nat_lt_next_two_pow (B : ℕ) : B < 2^(B+1) := by
  have h : ∀ n : ℕ, n+1 ≤ 2^n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]
      omega
  exact Nat.lt_of_succ_le ((by omega : B+1 ≤ (B+1)+1).trans (h (B+1)))

theorem geometric_bucket {I : Type*} [Fintype I] {m B : ℕ}
    (P : FiniteLaw I) (c : I → Fin m → Fin B) (e : I → Fin m → ℝ)
    (σ δ α A : ℝ) (hσ : 0 < σ) (hα : α ≤ 1/4) (hA : 20 ≤ A)
    (hI : 2 ≤ Fintype.card I) (hP : ∀ i, P.w i = (Fintype.card I : ℝ)⁻¹)
    (hsep : ∀ h g, h ≠ g → σ/2 ≤
      (∑ i, (centerVal (c h) i - centerVal (c g) i)^2)/(m : ℝ))
    (he : ∀ h i, 0 ≤ e h i) (hmean : ∀ h, (∑ i, (e h i)^2)/(m : ℝ) ≤ δ*σ)
    (hδ : 4*(2048/3)*δ ≤ 1/128) :
    ∃ (z : Fin m → Fin B) (n : ℕ) (W : Finset (Triple m)),
      W.Nonempty ∧ W ⊆ tripleSet m (B+1) ∧
      (∀ j ∈ W,
        let p := farMass P c z j.1 j.2.1 j.2.2
        let a := middleMass P c z j.1 j.2.1 j.2.2
        let b := errorMass P e j.1 j.2.2
        0 < p ∧ bucketT n ≤ p ∧ p < 2*bucketT n ∧
          p ≤ a ∧ a ≤ 1/2 ∧ a ≤ A*p ∧ b ≤ p/4) ∧
      σ*(1-Real.exp (-(3/4)*Real.log 2))/256 <
        (∑ j ∈ W, tripleWeight j)*posPow (bucketT n) α := by
  classical
  obtain ⟨z,hmed⟩ := coordinate_median_vector (by omega : 0 < Fintype.card I) c
  let S := tripleSet m (B+1)
  let p (j : Triple m) := farMass P c z j.1 j.2.1 j.2.2
  let a (j : Triple m) := middleMass P c z j.1 j.2.1 j.2.2
  let b (j : Triple m) := errorMass P e j.1 j.2.2
  have hf (j) : 0 ≤ p j ∧ p j ≤ a j := ⟨eventProb_nonneg _ _,
    triple_far_le_middle P c z j.1 j.2.1 j.2.2⟩
  have ha (j) : a j ≤ 1/2 := middle_masses_at_most_half P hP (by omega) c z hmed j.1 j.2.1 j.2.2
  have hb (j) : 0 ≤ b j := eventProb_nonneg _ _
  have ⟨hfp,hmp,heb⟩ := weighted_triple_estimates P c z e B (nat_lt_next_two_pow B)
    σ δ hσ.le hI hP hsep he hmean
  obtain ⟨g,hg,n,hn,hheavy⟩ := retained_heavy_bucket S tripleWeight p a b A (2048/3) δ σ α
    hA hα hσ (fun j _ => by unfold tripleWeight; positivity) (fun j _ => hf j) (fun j _ => ha j)
    (fun j _ => hb j) hfp hmp heb hδ
  let R := S.filter (fun j => 0 < p j ∧ a j ≤ A*p j ∧ b j ≤ p j/4)
  let W := R.filter (fun j => g j = n)
  obtain ⟨j,hj,hjn⟩ := Finset.mem_image.mp hn
  have hW : W.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,hjn⟩⟩
  refine ⟨z,n,W,hW,(Finset.filter_subset _ _).trans (Finset.filter_subset _ _),?_,hheavy⟩
  intro j h
  obtain ⟨hR,hgn⟩ := Finset.mem_filter.mp h
  obtain ⟨_, hp₀, ha₀, hb₀⟩ := Finset.mem_filter.mp hR
  obtain ⟨_, hl, hu⟩ := hg j hR
  rw [hgn] at hl hu
  exact ⟨hp₀,hl,hu,(hf j).2,ha j,ha₀,hb₀⟩

end CenterCount
#print axioms CenterCount.nat_lt_next_two_pow
#print axioms CenterCount.geometric_bucket

-- Source: CenterChosenTest

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

theorem dyadic_cases (n : ℕ) :
    (2^n : ℕ) = 1 ∨ (2^n : ℕ) = 2 ∨ ∃ s : ℕ, 0 < s ∧ (2^n : ℕ) = 4*s := by
  cases n with
  | zero => exact Or.inl (by norm_num)
  | succ n =>
    cases n with
    | zero => exact Or.inr (Or.inl (by norm_num))
    | succ n =>
      exact Or.inr (Or.inr ⟨2^n,by positivity,by rw [pow_succ,pow_succ]; ring⟩)

theorem separating_test_from_far_mass {I : Type*} [Fintype I] {m B : ℕ}
    (P : FiniteLaw I) (hP : ∀ h, P.w h = (Fintype.card I : ℝ)⁻¹)
    (hI : 0 < Fintype.card I) (c : I → Fin m → Fin B) (z : Fin m → Fin B)
    (i : Fin m) (ω : Bool) (n : ℕ)
    (hp : 0 < farMass P c z i ω n) :
    ∃ j : Test m B, j.1 = i ∧
    (∀ h, (2 : ℝ)^n ≤ (gapAt c z i ω h : ℝ) →
      (2 : ℝ)^n/8 ≤ if ω then centerVal (c h) i - (j.2.val.val : ℝ)
                            else (j.2.val.val : ℝ) - centerVal (c h) i) ∧
    (∀ h, (gapAt c z i ω h : ℝ) ≤ (2 : ℝ)^n/2 →
      (2 : ℝ)^n/8 ≤ if ω then (j.2.val.val : ℝ) - centerVal (c h) i
                            else centerVal (c h) i - (j.2.val.val : ℝ)) := by
  classical
  unfold farMass at hp
  rw [uniform_event_card P hP] at hp
  have hCard : 0 < (Finset.univ.filter (fun h => (2 : ℝ)^n ≤ (gapAt c z i ω h : ℝ))).card := by
    have hc : (0 : ℝ) < Fintype.card I := by exact_mod_cast hI
    have h := (lt_div_iff₀ hc).mp hp
    rw [zero_mul] at h
    exact_mod_cast h
  obtain ⟨h,hh⟩ := Finset.card_pos.mp hCard
  have hfar : ((2^n : ℕ) : ℝ) ≤ (orientedGap ω (z i).val (c h i).val : ℝ) := by
    simpa [gapAt] using (Finset.mem_filter.mp hh).2
  have hz₀ : (0 : ℤ) ≤ (z i).val := by positivity
  have hk₀ : (0 : ℤ) ≤ (c h i).val := by positivity
  have hz₁ : ((z i).val : ℤ) < B := by exact_mod_cast (z i).isLt
  have hk₁ : ((c h i).val : ℤ) < B := by exact_mod_cast (c h i).isLt
  obtain ⟨t,ht₀,ht₁,hf,hl⟩ := legal_dyadic_threshold ω B (z i).val (c h i).val
    (2^n) hz₀ hz₁ hk₀ hk₁ (dyadic_cases n) hfar
  have ht : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht₀.le
  have htB : t.toNat < B := by exact_mod_cast (show ((t.toNat : ℕ) : ℤ) < B by rwa [ht])
  have htP : 0 < t.toNat := by exact_mod_cast (show (0 : ℤ) < ((t.toNat : ℕ) : ℤ) by rwa [ht])
  have htR : ((t.toNat : ℕ) : ℝ) = t := by exact_mod_cast ht
  refine ⟨⟨i,⟨⟨t.toNat,htB⟩,htP⟩⟩,rfl,?_,?_⟩
  · intro a ha
    simpa [centerVal, htR] using hf ((c a i).val : ℤ) (by simpa [gapAt] using ha)
  · intro a ha
    simpa [centerVal, htR] using hl ((c a i).val : ℤ) (by simpa [gapAt] using ha)

end CenterCount
#print axioms CenterCount.dyadic_cases
#print axioms CenterCount.separating_test_from_far_mass

-- Source: CenterBranchSizes

namespace CenterCount

theorem card_after_discard {I : Type*} [DecidableEq I] (A B : Finset I) :
    (A.card : ℝ) - B.card ≤ ((A \ B).card : ℝ) := by
  have h : ((A \ B).card : ℝ) + (A ∩ B).card = A.card := by
    exact_mod_cast Finset.card_sdiff_add_card_inter A B
  have hi : ((A ∩ B).card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  linarith

/-- Exact branch-size inequalities. 'far' and 'middle' are the two
nested positive-tail tests; 'error' is the set of high-radius centers. -/
theorem branch_size_bounds {I : Type*} [DecidableEq I] (H far middle error : Finset I)
    (hfa : far ⊆ middle) (haH : middle ⊆ H)
    (ha : (middle.card : ℝ) ≤ H.card/2)
    (hb : (error.card : ℝ) ≤ far.card/4) :
    (3/4)*(far.card : ℝ) ≤ ((far \ error).card : ℝ) ∧
    ((far \ error).card : ℝ) ≤ H.card/2 ∧
    (3/8)*(H.card : ℝ) ≤ (((H \ middle) \ error).card : ℝ) ∧
    ((H \ middle).card : ℝ) = (H.card : ℝ) - middle.card ∧
    ((H \ middle).card : ℝ) ≤ (H.card : ℝ) - far.card := by
  have hs := card_after_discard far error
  have hL := card_after_discard (H \ middle) error
  have hfa' : (far.card : ℝ) ≤ middle.card := by exact_mod_cast Finset.card_le_card hfa
  have hs' : ((far \ error).card : ℝ) ≤ far.card := by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  have hEq : ((H \ middle).card : ℝ) = (H.card : ℝ) - middle.card := by
    have he : ((H \ middle).card : ℝ) + middle.card = H.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card haH
    linarith
  exact ⟨by linarith,by linarith,by linarith, hEq, by linarith⟩

theorem unbalanced_branch_lower {I : Type*} [DecidableEq I]
    (H far middle error : Finset I) (t A : ℝ)
    (hfa : far ⊆ middle) (haH : middle ⊆ H)
    (ha : (middle.card : ℝ) ≤ H.card/2)
    (hb : (error.card : ℝ) ≤ far.card/4) (hA : 0 ≤ A)
    (ht₀ : t * H.card ≤ far.card) (ht₁ : (far.card : ℝ) ≤ 2*t*H.card)
    (ha' : (middle.card : ℝ) ≤ A*far.card) :
    (3*t/4)*(H.card : ℝ) ≤ ((far \ error).card : ℝ) ∧
    (1-2*A*t)*(H.card : ℝ) ≤ ((H \ middle).card : ℝ) := by
  obtain ⟨hsm, _, _, hlarge, _⟩ := branch_size_bounds H far middle error hfa haH ha hb
  have hh := mul_le_mul_of_nonneg_left ht₁ hA
  exact ⟨by nlinarith,by nlinarith⟩

end CenterCount
#print axioms CenterCount.card_after_discard
#print axioms CenterCount.branch_size_bounds
#print axioms CenterCount.unbalanced_branch_lower

-- Source: CenterBranchGeometry

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

noncomputable def farCenters {I : Type*} [Fintype I] {m B : ℕ}
    (c : I → Fin m → Fin B) (z : Fin m → Fin B) (i : Fin m) (ω : Bool) (n : ℕ) : Finset I :=
  Finset.univ.filter (fun h => (2 : ℝ)^n ≤ (gapAt c z i ω h : ℝ))

noncomputable def middleCenters {I : Type*} [Fintype I] {m B : ℕ}
    (c : I → Fin m → Fin B) (z : Fin m → Fin B) (i : Fin m) (ω : Bool) (n : ℕ) : Finset I :=
  Finset.univ.filter (fun h => (2 : ℝ)^n/2 < (gapAt c z i ω h : ℝ))

noncomputable def errorCenters {I : Type*} [Fintype I] {m : ℕ}
    (e : I → Fin m → ℝ) (i : Fin m) (n : ℕ) : Finset I :=
  Finset.univ.filter (fun h => (2 : ℝ)^n/16 < e h i)

open scoped Classical in
theorem reviewed_branch_sizes
    {I : Type*} [Fintype I] {m B : ℕ}
    (P : FiniteLaw I) (hP : ∀ i, P.w i = (Fintype.card I : ℝ)⁻¹)
    (hI : 0 < Fintype.card I) (c : I → Fin m → Fin B) (z : Fin m → Fin B)
    (e : I → Fin m → ℝ) (i : Fin m) (ω : Bool) (n : ℕ)
    (hp : 0 < farMass P c z i ω n)
    (ha : middleMass P c z i ω n ≤ 1/2)
    (hb : errorMass P e i n ≤ farMass P c z i ω n/4) :
    let l := (Fintype.card I : ℝ)
    let p := farMass P c z i ω n
    let a := middleMass P c z i ω n
    let Far := farCenters c z i ω n
    let Mid := middleCenters c z i ω n
    let Err := errorCenters e i n
    let Sm := Far \ Err
    let Lg := Finset.univ \ Mid
    let Balg := Lg \ Err
    Sm.Nonempty ∧ (3/4)*p*l ≤ (Sm.card : ℝ) ∧ (Sm.card : ℝ) ≤ p*l ∧
      (Sm.card : ℝ) ≤ l/2 ∧ (Lg.card : ℝ) = (1-a)*l ∧ (Lg.card : ℝ) ≤ (1-p)*l ∧
      (3/8)*l ≤ (Balg.card : ℝ) ∧ (Balg.card : ℝ) ≤ (1-p)*l := by
  classical
  let l := (Fintype.card I : ℝ)
  let Far := farCenters c z i ω n
  let Mid := middleCenters c z i ω n
  let Err := errorCenters e i n
  let Sm := Far \ Err
  let Lg := Finset.univ \ Mid
  let Balg := Lg \ Err
  let p := farMass P c z i ω n
  let a := middleMass P c z i ω n
  let b := errorMass P e i n
  have hl : 0 < l := by
    change (0 : ℝ) < Fintype.card I
    exact_mod_cast hI
  have hFar : (Far.card : ℝ)/l = p := (uniform_event_card P hP _).symm
  have hMid : (Mid.card : ℝ)/l = a := (uniform_event_card P hP _).symm
  have hErr : (Err.card : ℝ)/l = b := (uniform_event_card P hP _).symm
  have hFp : (Far.card : ℝ) = p*l := (div_eq_iff hl.ne').mp hFar
  have hMa : (Mid.card : ℝ) = a*l := (div_eq_iff hl.ne').mp hMid
  have hEb : (Err.card : ℝ) = b*l := (div_eq_iff hl.ne').mp hErr
  have hFarMid : Far ⊆ Mid := by
    intro j hj
    have hh := (Finset.mem_filter.mp hj).2
    have hn : 0 < (2 : ℝ)^n := by positivity
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith⟩
  have ha' : (Mid.card : ℝ) ≤ (Finset.univ : Finset I).card/2 := by
    rw [hMa,Finset.card_univ]
    have h := mul_le_mul_of_nonneg_right ha hl.le
    linarith
  have hb' : (Err.card : ℝ) ≤ Far.card/4 := by
    rw [hEb,hFp]
    have h := mul_le_mul_of_nonneg_right hb hl.le
    linarith
  obtain ⟨hsm,hsm₂,hbal,hLg,hLg₂⟩ := branch_size_bounds Finset.univ Far Mid Err
    hFarMid (Finset.subset_univ Mid) ha' hb'
  change Sm.Nonempty ∧ (3/4)*p*l ≤ (Sm.card : ℝ) ∧ (Sm.card : ℝ) ≤ p*l ∧
      (Sm.card : ℝ) ≤ l/2 ∧ (Lg.card : ℝ) = (1-a)*l ∧ (Lg.card : ℝ) ≤ (1-p)*l ∧
      (3/8)*l ≤ (Balg.card : ℝ) ∧ (Balg.card : ℝ) ≤ (1-p)*l
  have hsm₁ : (3/4)*p*l ≤ (Sm.card : ℝ) := by rw [mul_assoc, ← hFp]; exact hsm
  have hpp : 0 < p := hp
  have hsm₀ : Sm.Nonempty := Finset.card_pos.mp (by exact_mod_cast
    (show (0 : ℝ) < Sm.card from (show 0 < (3/4)*p*l by positivity).trans_le hsm₁))
  have hSmFar : (Sm.card : ℝ) ≤ Far.card := by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  have hBalLg : (Balg.card : ℝ) ≤ Lg.card := by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  simp only [Finset.card_univ] at hsm₂ hbal hLg hLg₂
  have hLgEq : (Lg.card : ℝ) = (1-a)*l := by
    rw [sub_mul, one_mul, ← hMa]
    exact hLg
  have hLgLe : (Lg.card : ℝ) ≤ (1-p)*l := by
    rw [sub_mul, one_mul, ← hFp]
    exact hLg₂
  exact ⟨hsm₀,hsm₁,hSmFar.trans_eq hFp,hsm₂,hLgEq,hLgLe,hbal,hBalLg.trans hLgLe⟩

end CenterCount
#print axioms CenterCount.reviewed_branch_sizes
