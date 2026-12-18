import CenterCountingSteps
import SauerPrefixKernel
import Mathlib.Data.Real.Archimedean

-- Source: CenterGrowth

namespace CenterCount

/-- The exponential cutoff used for the long levels of the witness potential.
A quadratic term of the exponential series suffices uniformly in s/d. -/
theorem sauer_long_level_bound {d s rate : ℝ} (hd : 0 < d) (hrate : 0 < rate)
    (hs : 2 * Real.exp 1 / rate^2 ≤ s / d) :
    Real.exp 1 * (s/d) ≤ Real.exp (rate * (s/d)) := by
  let t := s / d
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hs
  have h₁ := (div_le_iff₀ (sq_pos_of_pos hrate)).mp hs
  have h₂ := mul_le_mul_of_nonneg_right h₁ ht.le
  have h₃ : Real.exp 1 * t ≤ (rate*t)^2 / 2 := by
    change 2 * Real.exp 1 * t ≤ t * rate ^ 2 * t at h₂
    nlinarith
  have h₄ := Real.pow_div_factorial_le_exp (x := rate*t) (by positivity) 2
  norm_num at h₄
  exact h₃.trans h₄

theorem long_level_pow {d s : ℕ} {rate : ℝ} (hd : 0 < d) (hrate : 0 < rate)
    (hs : 2 * Real.exp 1 / rate^2 ≤ (s : ℝ) / d) :
    (Real.exp 1 * (s : ℝ) / d)^d ≤ Real.exp (rate * s) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hbase := sauer_long_level_bound hd' hrate hs
  rw [← mul_div_assoc] at hbase
  have hs' : 0 ≤ (Real.exp 1 * (s : ℝ) / d) := by positivity
  have hp := pow_le_pow_left₀ hs' hbase d
  rw [← Real.exp_nat_mul] at hp
  have hexp : (d : ℝ) * (rate * ((s : ℝ) / d)) = rate * (s : ℝ) := by
    field_simp
    <;> ring
  rwa [hexp] at hp

end CenterCount
#print axioms CenterCount.sauer_long_level_bound
#print axioms CenterCount.long_level_pow

namespace CenterCount

/-- Short-support exponent, with the small s<d regime handled separately. -/
theorem short_level_entropy_exponent {s d n C : ℝ}
    (hs : 0 < s) (hd : 0 < d) (hdn : d ≤ n) (hC : 1 ≤ C) (hshort : s ≤ C*d) :
    s * Real.log (Real.exp 1 * n / s) ≤ C*d * Real.log (Real.exp 1 * n / d) := by
  let Z := Real.exp 1 * n
  have hn : 0 < n := hd.trans_le hdn
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hl : 1 ≤ Real.log (Z/d) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    exact (le_div_iff₀ hd).mpr (mul_le_mul_of_nonneg_left hdn (Real.exp_nonneg 1))
  change s * Real.log (Z/s) ≤ C*d * Real.log (Z/d)
  by_cases hds : d ≤ s
  · have hrat : Z/s ≤ Z/d := div_le_div_of_nonneg_left hZ.le hd hds
    have hlog := Real.log_le_log (div_pos hZ hs) hrat
    exact (mul_le_mul_of_nonneg_left hlog hs.le).trans
      (mul_le_mul_of_nonneg_right hshort (by linarith))
  · have hsd : s ≤ d := (lt_of_not_ge hds).le
    have hEq : Z/s = Z/d * (d/s) := by field_simp <;> ring
    rw [hEq, Real.log_mul (div_pos hZ hd).ne' (div_pos hd hs).ne', mul_add]
    have hp := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hd hs)) hs.le
    have haux : s * (d / s - 1) = d - s := by field_simp <;> ring
    rw [haux] at hp
    have hsl := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hsd)
    have hs₀ : s * Real.log (Z/d) + s * Real.log (d/s) ≤ d * Real.log (Z/d) := by
      nlinarith [hp,hsl]
    refine hs₀.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    simpa using mul_le_mul_of_nonneg_right hC hd.le

end CenterCount
#print axioms CenterCount.short_level_entropy_exponent

namespace CenterCount

/-- The small-support term explicitly includes the q contribution. -/
theorem short_level_with_exponent {s d q : ℕ} {n Cs Cq : ℝ}
    (hs : 0 < s) (hd : 0 < d) (hdn : (d : ℝ) ≤ n)
    (hCs : 1 ≤ Cs) (hCq : 0 ≤ Cq) (hshort : (s : ℝ) ≤ Cs * d)
    (hq : (q : ℝ) ≤ Cq * Real.log (Real.exp 1 * n / d)) :
    Real.exp ((s : ℝ) * Real.log (Real.exp 1 * n / s)) * (((4 : ℝ)/3)^s)^q ≤
      Real.exp ((Cs + Cs*Cq*Real.log (4/3)) * d * Real.log (Real.exp 1 * n / d)) := by
  let L := Real.log (Real.exp 1 * n / d)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn : 0 < n := hd'.trans_le hdn
  have hL : 0 ≤ L := by
    apply Real.log_nonneg
    apply (le_div_iff₀ hd').mpr
    rw [one_mul]
    exact hdn.trans (le_mul_of_one_le_left hn.le (Real.one_le_exp (by norm_num)))
  have h1 := short_level_entropy_exponent hs' hd' hdn hCs hshort
  have h2 := mul_le_mul hq hshort hs'.le (mul_nonneg hCq hL)
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4/3))
  have he : (((4 : ℝ)/3)^s)^q =
      Real.exp ((q : ℝ) * ((s : ℝ) * Real.log (4/3))) := by
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 4/3)]
  rw [he, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change (s : ℝ) * Real.log (Real.exp 1 * n / s) +
      (q : ℝ) * ((s : ℝ) * Real.log (4/3)) ≤ (Cs + Cs*Cq*Real.log (4/3)) * d * L
  change (s : ℝ) * Real.log (Real.exp 1 * n / s) ≤ Cs * d * L at h1
  nlinarith [h1,h3]

end CenterCount
#print axioms CenterCount.short_level_with_exponent

-- Source: CenterSauerTail

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

theorem choose_le_exp_level {n s : ℕ} (hs : 0 < s) (hsn : s ≤ n) :
    (n.choose s : ℝ) ≤ (Real.exp 1 * (n : ℝ)/s)^s := by
  exact (Finset.single_le_sum (fun i _ => by positivity)
    (Finset.mem_Iic.mpr (le_rfl : s ≤ s))).trans (choose_sum_exp_bound hs hsn)

theorem long_level_numeric_tail {n s q d : ℕ} (hd : 0 < d) (hds : d ≤ s)
    (hsn : s ≤ n)
    (hcut : Real.exp 1 * (n : ℝ) / d *
      Real.exp (-(q : ℝ)*Real.log (3/2)/2) ≤ 1/2) :
    (n.choose s : ℝ) * (Real.exp ((s : ℝ)*Real.log (3/2)/2) / (3/2)^s)^q ≤ (1/2)^s := by
  let b : ℝ := 3/2
  let a := Real.log b / 2
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs' : (0 : ℝ) < s := by exact_mod_cast hd.trans_le hds
  have hds' : (d : ℝ) ≤ s := by exact_mod_cast hds
  have hba : 0 < b := by norm_num [b]
  have hnorm : Real.exp ((s : ℝ)*Real.log b/2) / b^s = Real.exp (-(s : ℝ)*a) := by
    have hbpow : b^s = Real.exp ((s : ℝ) * Real.log b) := by
      rw [Real.exp_nat_mul, Real.exp_log hba]
    rw [hbpow, ← Real.exp_sub]
    congr 1
    dsimp [a]
    ring
  have hpow : (Real.exp (-(s : ℝ)*a))^q = (Real.exp (-(q : ℝ)*a))^s := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    ring
  change (n.choose s : ℝ) * (Real.exp ((s : ℝ)*Real.log b/2) / b^s)^q ≤ (1/2)^s
  rw [hnorm,hpow]
  have hchoose := choose_le_exp_level (hd.trans_le hds) hsn
  refine (mul_le_mul_of_nonneg_right hchoose (by positivity)).trans ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hab : Real.exp 1 * (n : ℝ) / s ≤ Real.exp 1 * (n : ℝ) / d :=
    div_le_div_of_nonneg_left (by positivity) hd' hds'
  refine (mul_le_mul_of_nonneg_right hab (Real.exp_nonneg _)).trans ?_
  have he : -(q : ℝ)*a = -(q : ℝ)*Real.log (3/2)/2 := by
    dsimp [a,b]
    ring
  rwa [he]

end CenterCount
#print axioms CenterCount.choose_le_exp_level
#print axioms CenterCount.long_level_numeric_tail

namespace CenterCount
open CriticalEntropy

theorem actual_potential_tail_level
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) (H : Finset I)
    (E : I → Finset Row) (U : Finset (Test m B)) (k q d s : ℕ)
    (hB : ∀ r i, x r i ≤ B)
    (hdim : ∀ T : Finset (Fin m × ℕ), (∀ j ∈ T, 0 < j.2 ∧ j.2 < B) →
      StrictShatters (Set.range x) T → T.card ≤ d)
    (hd : 0 < d) (hds : d ≤ s) (hsn : s ≤ U.card)
    (hscale : 2*Real.exp 1 / ((Real.log (3/2))/2)^2 ≤ (s : ℝ)/d)
    (hcut : Real.exp 1 * (U.card : ℝ) / d *
      Real.exp (-(q : ℝ)*Real.log (3/2)/2) ≤ 1/2) :
    (∑ S ∈ U.powersetCard s,
      (((witnessSet x P H E U S k).card : ℝ) / (3/2)^S.card)^q) ≤ (1/2)^s := by
  have hlog : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have hl (S : Finset (Test m B)) (hS : S ∈ U.powersetCard s) :
      ((witnessSet x P H E U S k).card : ℝ) ≤ Real.exp ((s : ℝ)*Real.log (3/2)/2) := by
    have hh := witnessed_card_le_sauer x P H E U S k d hB hdim
    rw [(Finset.mem_powersetCard.mp hS).2] at hh
    have hh' : ((witnessSet x P H E U S k).card : ℝ) ≤ ∑ j ∈ Finset.Iic d, (s.choose j : ℝ) := by
      exact_mod_cast hh
    refine hh'.trans ((choose_sum_exp_bound hd hds).trans ?_)
    have hrate : 0 < Real.log (3/2)/2 := by linarith
    convert long_level_pow hd hrate hscale using 2 <;> ring
  exact (potential_level_bound x P H E U k q s _ hl).trans
    (long_level_numeric_tail hd hds hsn hcut)

end CenterCount
#print axioms CenterCount.actual_potential_tail_level

-- Source: CenterShortPotential

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

theorem witnessed_card_le_binary {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) (H : Finset I)
    (E : I → Finset Row) (U S : Finset (Test m B)) (k : ℕ) :
    (witnessSet x P H E U S k).card ≤ 2^S.card := by
  classical
  let F := witnessSet x P H E U S k
  let restrict (b : Test m B → Bool) (j : S) := b j.val
  have hinj : Set.InjOn restrict (F : Set (Test m B → Bool)) := by
    intro a ha b hb he
    have ha' := witness_canonical ha
    have hb' := witness_canonical hb
    funext j
    by_cases hj : j ∈ S
    · exact congrFun he ⟨j,hj⟩
    · exact (ha' _ hj).trans (hb' _ hj).symm
  calc
    _ = (F.image restrict).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (S → Bool) := Finset.card_le_univ _
    _ = _ := by simp [Fintype.card_coe S]

theorem actual_short_potential_level
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) (H : Finset I) (E : I → Finset Row)
    (U : Finset (Test m B)) (k q d s n : ℕ) (Cs Cq : ℝ)
    (hs : 0 < s) (hd : 0 < d) (hdn : d ≤ n) (hsU : s ≤ n) (hU : U.card ≤ n)
    (hCs : 1 ≤ Cs) (hCq : 0 ≤ Cq) (hshort : (s : ℝ) ≤ Cs*d)
    (hq : (q : ℝ) ≤ Cq*Real.log (Real.exp 1 * (n : ℝ)/d)) :
    (∑ S ∈ U.powersetCard s,
      (((witnessSet x P H E U S k).card : ℝ) / (3/2)^S.card)^q) ≤
      Real.exp ((Cs + Cs*Cq*Real.log (4/3))*d*Real.log (Real.exp 1*(n : ℝ)/d)) := by
  classical
  have hcard (S : Finset (Test m B)) (hS : S ∈ U.powersetCard s) :
      ((witnessSet x P H E U S k).card : ℝ) ≤ (2 : ℝ)^s := by
    rw [← (Finset.mem_powersetCard.mp hS).2]
    exact_mod_cast witnessed_card_le_binary x P H E U S k
  have h₀ := potential_level_bound x P H E U k q s ((2 : ℝ)^s) hcard
  have hChoose₀ : (U.card.choose s : ℝ) ≤ n.choose s := by
    exact_mod_cast Nat.choose_le_choose s hU
  have hChoose := hChoose₀.trans (choose_le_exp_level hs hsU)
  have hnp : (0 : ℝ) < n := by exact_mod_cast hd.trans_le hdn
  have hsp : (0 : ℝ) < s := by exact_mod_cast hs
  have hx : 0 < Real.exp 1*(n : ℝ)/s := by positivity
  rw [← Real.exp_log hx, ← Real.exp_nat_mul] at hChoose
  rw [← div_pow, show ((2 : ℝ)/(3/2)) = 4/3 by norm_num] at h₀
  refine h₀.trans ((mul_le_mul_of_nonneg_right hChoose (by positivity)).trans ?_)
  exact short_level_with_exponent hs hd (by exact_mod_cast hdn) hCs hCq hshort hq

end CenterCount
#print axioms CenterCount.witnessed_card_le_binary
#print axioms CenterCount.actual_short_potential_level

-- Source: CenterLevelTotals

open scoped BigOperators
namespace CenterCount

theorem geometric_half_sum (n : ℕ) :
    (∑ s ∈ Finset.range n, ((1 : ℝ)/2)^s) = 2 - 2*((1 : ℝ)/2)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show ((1 : ℝ)/2)^(n+1) = (1/2)^n*(1/2) from pow_succ _ _]
    ring

theorem level_count_within_entropy {d n k : ℕ} (hd : 0 < d) (hdn : d ≤ n) (hk : k ≤ n) :
    (k : ℝ)+1 ≤ Real.exp ((d : ℝ)*Real.log (Real.exp 1 * (n : ℝ)/d)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hdn' : (d : ℝ) ≤ n := by exact_mod_cast hdn
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hd.trans_le hdn
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hlog := short_level_entropy_exponent (s := 1) (d := d) (n := n) (C := 1)
    (by norm_num) hd' hdn' (by norm_num) (by linarith)
  norm_num at hlog
  have hExp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by positivity : 0 < Real.exp 1 * (n : ℝ))] at hExp
  have he := Real.add_one_le_exp 1
  have he' : 2 ≤ Real.exp 1 := by linarith
  have hn' := mul_le_mul_of_nonneg_right he' (show 0 ≤ (n : ℝ) by positivity)
  linarith

theorem sum_potential_levels_bound (k : ℕ) (v : ℕ → ℝ) (A L : ℝ)
    (hA : 0 ≤ A) (hL : 1 ≤ L) (hCount : (k : ℝ)+1 ≤ Real.exp L)
    (hLevel : ∀ s ∈ Finset.range (k+1), v s ≤ Real.exp (A*L) ∨ v s ≤ (1/2)^s) :
    (∑ s ∈ Finset.range (k+1), v s) ≤ Real.exp ((A+3)*L) := by
  have hsum : (∑ s ∈ Finset.range (k+1), v s) ≤
      (∑ s ∈ Finset.range (k+1), (Real.exp (A*L) + (1/2)^s)) := by
    apply Finset.sum_le_sum
    intro s hs
    rcases hLevel s hs with h | h
    · linarith [show 0 ≤ ((1:ℝ)/2)^s by positivity]
    · linarith [Real.exp_nonneg (A*L)]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, geometric_half_sum] at hsum
  have hmult := mul_le_mul_of_nonneg_right hCount (Real.exp_nonneg (A*L))
  rw [← Real.exp_add, show L + A*L = (A+1)*L by ring] at hmult
  have hLp : 0 < L := by linarith
  have hbig : 1 ≤ Real.exp ((A+1)*L) := Real.one_le_exp (by positivity)
  have he : 3 ≤ Real.exp (2*L) := by
    linarith [Real.add_one_le_exp (2*L)]
  have hfin := mul_le_mul_of_nonneg_right he (Real.exp_nonneg ((A+1)*L))
  rw [← Real.exp_add, show 2*L+(A+1)*L = (A+3)*L by ring] at hfin
  linarith [show 0 ≤ ((1:ℝ)/2)^(k+1) by positivity]

end CenterCount
#print axioms CenterCount.geometric_half_sum
#print axioms CenterCount.level_count_within_entropy
#print axioms CenterCount.sum_potential_levels_bound

-- Source: CenterPotentialUpper

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

/-- Actual uniform potential bound using the source's short/long support
split, with all q-dependent short terms explicitly accounted for. -/
theorem potential_upper_and_tail
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) (H : Finset I) (E : I → Finset Row)
    (U : Finset (Test m B)) (k q d n : ℕ) (Cs Cq : ℝ)
    (hB : ∀ r i, x r i ≤ B) (hDim : ∀ T : Finset (Fin m × ℕ),
      (∀ j ∈ T, 0 < j.2 ∧ j.2 < B) → StrictShatters (Set.range x) T → T.card ≤ d)
    (hd : 0 < d) (hdn : d ≤ n) (hkn : k ≤ n) (hUn : U.card ≤ n)
    (hCs : 1 ≤ Cs) (hCq : 0 ≤ Cq) (hScale : 2*Real.exp 1 / (Real.log (3/2)/2)^2 ≤ Cs)
    (hsk : Cs*d ≤ (k : ℝ)) (hq : (q : ℝ) ≤ Cq*Real.log (Real.exp 1*(n : ℝ)/d))
    (hcut : Real.exp 1 * (n : ℝ) / d * Real.exp (-(q : ℝ)*Real.log (3/2)/2) ≤ 1/2) :
    let L := (d : ℝ)*Real.log (Real.exp 1*(n : ℝ)/d)
    let A := Cs + Cs*Cq*Real.log (4/3)
    potential x P H E U k q ≤ Real.exp ((A+3)*L) ∧
      (∑ S ∈ U.powersetCard k,
        (((witnessSet x P H E U S k).card : ℝ) / (3/2)^S.card)^q) ≤ (1/2)^k := by
  classical
  let L := (d : ℝ)*Real.log (Real.exp 1*(n : ℝ)/d)
  let A := Cs + Cs*Cq*Real.log (4/3)
  let v (s : ℕ) := ∑ S ∈ U.powersetCard s,
    (((witnessSet x P H E U S k).card : ℝ) / (3/2)^S.card)^q
  have hA : 0 ≤ A := by
    have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4/3)
    have hC : 0 ≤ Cs := by linarith
    dsimp [A]
    positivity
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hdn' : (d : ℝ) ≤ n := by exact_mod_cast hdn
  have hLog : 1 ≤ Real.log (Real.exp 1*(n : ℝ)/d) := by
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp _).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos 1)
        ((le_div_iff₀ hd').mpr (mul_le_mul_of_nonneg_left hdn' (Real.exp_nonneg 1)))
  have hL : 1 ≤ L := by
    dsimp [L]
    nlinarith [mul_nonneg (show 0 ≤ (d : ℝ)-1 by linarith)
      (show 0 ≤ Real.log (Real.exp 1*(n : ℝ)/d)-1 by linarith)]
  have hLong (s : ℕ) (h : Cs*d ≤ (s : ℝ)) : v s ≤ (1/2)^s := by
    by_cases hU : s ≤ U.card
    · have hs : (d : ℝ) ≤ s := by
        have hCs' := mul_le_mul_of_nonneg_right hCs hd'.le
        linarith
      have hds : d ≤ s := by exact_mod_cast hs
      have hsc : 2*Real.exp 1 / (Real.log (3/2)/2)^2 ≤ (s : ℝ)/d :=
        hScale.trans ((le_div_iff₀ hd').mpr h)
      have hu : (U.card : ℝ) ≤ n := by exact_mod_cast hUn
      have hcut' := (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (Real.exp_nonneg 1)) hd'.le)
        (Real.exp_nonneg (-(q : ℝ)*Real.log (3/2)/2))).trans hcut
      exact actual_potential_tail_level x P H E U k q d s hB hDim hd hds hU hsc hcut'
    · unfold v
      rw [Finset.powersetCard_eq_empty.mpr (lt_of_not_ge hU), Finset.sum_empty]
      positivity
  have hv₀ : v 0 ≤ 1 := by
    have hb (S : Finset (Test m B)) (hS : S ∈ U.powersetCard 0) :
        ((witnessSet x P H E U S k).card : ℝ) ≤ 1 := by
      have hh := witnessed_card_le_binary x P H E U S k
      rw [(Finset.mem_powersetCard.mp hS).2, pow_zero] at hh
      exact_mod_cast hh
    simpa [v] using potential_level_bound x P H E U k q 0 1 hb
  refine ⟨?_, hLong k hsk⟩
  rw [potential_decompose_levels]
  change (∑ s ∈ Finset.range (k + 1), v s) ≤ Real.exp ((A+3)*L)
  refine sum_potential_levels_bound k v A L hA hL (level_count_within_entropy hd hdn hkn) ?_
  intro s hs
  have hs₀ : s ≤ n := (Nat.le_of_lt_succ (Finset.mem_range.mp hs)).trans hkn
  by_cases hz : s = 0
  · subst s
    exact Or.inl (hv₀.trans (Real.one_le_exp (mul_nonneg hA (by linarith))))
  · by_cases hS : (s : ℝ) ≤ Cs*d
    · left
      have hh := actual_short_potential_level x P H E U k q d s n Cs Cq
        (by omega) hd hdn hs₀ hUn hCs hCq hS hq
      have heq : A*L = (Cs+Cs*Cq*Real.log (4/3))*d*Real.log (Real.exp 1*(n : ℝ)/d) := by
        dsimp [A,L]
        ring
      rwa [heq]
    · exact Or.inr (hLong s (le_of_lt (lt_of_not_ge hS)))

end CenterCount
#print axioms CenterCount.potential_upper_and_tail

-- Source: CenterEndgame

namespace CenterCount

/-- Reduce a cardinality counterexample to exactly the prescribed number
of centers, as in the initial reduction of the proposition. -/
theorem ceiling_subfamily {I : Type*} [Fintype I] (x : ℝ)
    (h : x < (Fintype.card I : ℝ)) :
    ∃ S : Finset I, S.card = ⌈x⌉₊ := by
  classical
  have hc : ⌈x⌉₊ ≤ (Finset.univ : Finset I).card := by
    rw [Finset.card_univ]
    exact Nat.ceil_le.mpr h.le
  obtain ⟨S, -, hs⟩ := Finset.exists_subset_card_eq hc
  exact ⟨S, hs⟩

/-- Final contradiction once the admissible-state potential estimates have
both been proved with the original constants and table size. -/
theorem exponential_endgame {α C K R d L M F : ℝ} (hα : 0 ≤ α)
    (hM : Real.exp (K*R) ≤ M) (hFl : Real.exp (α * Real.log M) ≤ F)
    (hFu : F ≤ Real.exp (C*d*L)) (hnum : C*d*L < α*K*R) :
    False := by
  have hlog := Real.log_le_log (Real.exp_pos (K*R)) hM
  rw [Real.log_exp] at hlog
  have hL := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog hα)
  rw [← mul_assoc] at hL
  have h := hL.trans (hFl.trans hFu)
  exact (not_le_of_gt hnum) (Real.exp_le_exp.mp h)

end CenterCount
#print axioms CenterCount.ceiling_subfamily
#print axioms CenterCount.exponential_endgame

namespace CenterCount

/-- Explicit selection of the final absolute K₀ after earlier constants
are fixed. Works for every log(eB/τ)≥1 simultaneously. -/
theorem choose_K0_last {α C : ℝ} (hα : 0 < α) (hC : 0 < C) (Kmin : ℝ) :
    ∃ K : ℝ, Kmin ≤ K ∧ 0 < K ∧
      ∀ L : ℝ, 1 ≤ L → C * (L + Real.log K) < α * K * L := by
  let t := max Kmin (max 2 (4*C/α))
  have ht₂ : 2 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have ht : 0 < t := by linarith
  have htK : Kmin ≤ t := le_max_left _ _
  have htC : 4*C/α ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Real.exp t, htK.trans ?_, Real.exp_pos _, ?_⟩
  · linarith [Real.add_one_le_exp t]
  · intro L hL
    have hL' : 0 < L := by linarith
    have hb := (div_le_iff₀ hα).mp htC
    have hb' := mul_le_mul_of_nonneg_right hb ht.le
    have hc := Real.pow_div_factorial_le_exp (x := t) ht.le 2
    norm_num at hc
    have hpower := mul_le_mul_of_nonneg_left hc hα.le
    have hbase : C*(1+t) < α * Real.exp t := by
      have hh := mul_pos hC (show 0 < t-1 by linarith)
      nlinarith [hb', hpower, hh]
    rw [Real.log_exp]
    calc
      _ ≤ C*((1+t)*L) := mul_le_mul_of_nonneg_left
        (by nlinarith [mul_nonneg ht.le (show 0 ≤ L-1 by linarith)]) hC.le
      _ = (C*(1+t))*L := by ring
      _ < _ := mul_lt_mul_of_pos_right hbase hL'

end CenterCount
#print axioms CenterCount.choose_K0_last

-- Source: CenterThresholdParameters

namespace CenterCount

/-- K₁ is fixed after C_h and K₀, and is independent of d, B, τ and σ.
The required threshold 8^(-2k) holds at the original choice of k,
including the additive ceiling error. -/
theorem threshold_exponent_budget {M k : ℕ} {Ch K₀ R : ℝ}
    (hM : 0 < M) (hM' : (M : ℝ) ≤ 2 * Real.exp (K₀*R))
    (hCh : 0 ≤ Ch) (hR : 1 ≤ R)
    (hk : (k : ℝ) ≤ Ch * Real.log M + 1) :
    Real.exp (-(2 * Real.log 8 * (Ch*(K₀ + Real.log 2)+1)) * R) ≤
      ((8 : ℝ)^(2*k))⁻¹ := by
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hlogM := Real.log_le_log hMp hM'
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp] at hlogM
  have hlog₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hKr : Ch * Real.log M + 1 ≤ (Ch*(K₀+Real.log 2)+1)*R := by
    have h₁ := mul_le_mul_of_nonneg_left hlogM hCh
    have h₂ := mul_nonneg (by positivity : 0 ≤ Ch * Real.log 2 + 1) (show 0 ≤ R-1 by linarith)
    nlinarith
  have hlog₈ : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hKr' := mul_le_mul_of_nonneg_left (hk.trans hKr) (show 0 ≤ 2*Real.log 8 by positivity)
  have heq : ((8 : ℝ) ^ (2*k))⁻¹ = Real.exp (-(((2*k : ℕ) : ℝ) * Real.log 8)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
  rw [heq]
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith

end CenterCount
#print axioms CenterCount.threshold_exponent_budget

-- Source: CenterLogDimension

namespace CenterCount

/-- Dimension-free logarithmic growth at the final potential comparison.
The coefficient depends only on the fixed sampling and history constants,
not on K₀ or the number of centers. -/
theorem center_log_dimension_bound (C A : ℝ) (hC : 1 ≤ C) (hA : 1 ≤ A) :
    ∃ D : ℝ, 0 < D ∧ ∀ (u B K d N k : ℝ),
      0 < u → 1 ≤ Real.log u → 0 < B → B ≤ u → 1 ≤ K → 0 < d → 0 < N → 0 < k →
      N ≤ 2*C*u^4*k → k ≤ A*K*d*Real.log u →
      Real.log (Real.exp 1*N*B/d) ≤ D*(Real.log u + Real.log K) := by
  let C' := Real.exp 1*2*C*A
  have hC' : 0 < C' := by dsimp [C']; positivity
  let D := max 1 (Real.log C' + 6)
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨D, by linarith,?_⟩
  intro u B K d N k hup hu hB hBu hK hd hN hk huN hkU
  have huL : 0 < Real.log u := by linarith
  have hKp : 0 < K := by linarith
  have hBal : Real.exp 1*N*B/d ≤ C'*K*u^5*Real.log u := by
    apply (div_le_iff₀ hd).mpr
    have h₁ := mul_le_mul_of_nonneg_right huN hB.le
    have h₂ := mul_le_mul_of_nonneg_left hBu
      (show 0 ≤ 2*C*u^4*k by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hkU
      (show 0 ≤ (2*C*u^4)*u by positivity)
    have h := mul_le_mul_of_nonneg_left (h₁.trans (h₂.trans
      (by convert h₃ using 1 <;> ring))) (Real.exp_nonneg 1)
    dsimp [C']
    rw [pow_succ]
    nlinarith only [h]
  have hlog := Real.log_le_log (by positivity : 0 < Real.exp 1*N*B/d) hBal
  rw [Real.log_mul (by positivity : C'*K*u^5 ≠ 0) huL.ne',
    Real.log_mul (by positivity : C'*K ≠ 0) (by positivity : u^5 ≠ 0),
    Real.log_mul hC'.ne' hKp.ne', Real.log_pow] at hlog
  have hlogL := Real.log_le_sub_one_of_pos huL
  have hLogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hD' : Real.log C' + 6 ≤ D := le_max_right _ _
  have hD'' : 6 ≤ D := by
    have hc : 1 ≤ C' := by
      dsimp [C']
      have he := Real.one_le_exp (show (0:ℝ) ≤ 1 by norm_num)
      have hCx : 1 ≤ Real.exp 1*C := by
        simpa using mul_le_mul he hC (by norm_num : (0:ℝ)≤1) (Real.exp_nonneg 1)
      have hAx : 1 ≤ (Real.exp 1*C)*A := by
        simpa using mul_le_mul hCx hA (by norm_num : (0:ℝ)≤1) (by positivity : 0 ≤ Real.exp 1*C)
      nlinarith
    have hc' := Real.log_nonneg hc
    linarith
  have hLogD := mul_le_mul_of_nonneg_right hD'' (show 0 ≤ Real.log u-1 by linarith)
  have hDK := mul_le_mul_of_nonneg_right hD hLogK
  nlinarith [hlog, hlogL, hLogD,hDK]

end CenterCount
#print axioms CenterCount.center_log_dimension_bound


-- Source: CenterOuterNumeric

namespace CenterCount

/-- Select outer constants after all local and sampling constants are fixed.
The last conjunct handles the logarithmic size of the table-test alphabet. -/
theorem choose_outer_parameters {α Ch Cs C Cpat : ℝ}
    (hα : 0 < α) (hCh : 1 ≤ Ch) (hCs : 1 ≤ Cs)
    (hC : 1 ≤ C) (hCpat : 0 < Cpat) (Mmin : ℕ) :
    ∃ K₀ K₁ A D : ℝ, 1 ≤ K₀ ∧ 0 < K₁ ∧ 1 ≤ A ∧ 0 < D ∧
    (∀ (u B K d N k : ℝ),
      0 < u → 1 ≤ Real.log u → 0 < B → B ≤ u → 1 ≤ K → 0 < d → 0 < N → 0 < k →
      N ≤ 2*C*u^4*k → k ≤ A*K*d*Real.log u →
      Real.log (Real.exp 1*N*B/d) ≤ D*(Real.log u+Real.log K)) ∧
    ∀ (L : ℝ) (d : ℕ), 1 ≤ L → 0 < d →
      let R := (d:ℝ)*L
      let M := ⌈Real.exp (K₀*R)⌉₊
      let k := ⌈Ch*Real.log (M:ℝ)⌉₊
      2 ≤ M ∧ Mmin ≤ M ∧ 3 ≤ k ∧ Cs*(d:ℝ) ≤ (k:ℝ) ∧
      Real.log (M:ℝ) ≤ (k:ℝ) ∧ Ch*Real.log (M:ℝ) ≤ (k:ℝ) ∧
      (k:ℝ) ≤ A*K₀*R ∧ Real.exp (-K₁*R) ≤ ((8:ℝ)^(2*k))⁻¹ ∧
      Cpat*(D*(L+Real.log K₀)) < α*K₀*L := by
  let A := Ch*(1+Real.log 2)+1
  have hlog₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hCh0 : 0 ≤ Ch := by linarith
  have hA : 1 ≤ A := by
    dsimp only [A]
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨D,hD,hLog⟩ := center_log_dimension_bound C A hC hA
  let Kmin : ℝ := max (max 3 Cs) (Mmin:ℝ)
  obtain ⟨K₀,hKmin,hKp,hend⟩ := choose_K0_last hα (mul_pos hCpat hD) Kmin
  have hK3 : (3:ℝ) ≤ K₀ :=
    ((le_max_left (3:ℝ) Cs).trans (le_max_left _ (Mmin:ℝ))).trans hKmin
  have hKCs : Cs ≤ K₀ :=
    ((le_max_right (3:ℝ) Cs).trans (le_max_left _ (Mmin:ℝ))).trans hKmin
  have hKM : (Mmin:ℝ) ≤ K₀ := (le_max_right _ _).trans hKmin
  have hK : 1 ≤ K₀ := by linarith
  let K₁ := 2*Real.log 8*(Ch*(K₀+Real.log 2)+1)
  have hlog₈ : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hK₁ : 0 < K₁ := by dsimp only [K₁]; positivity
  refine ⟨K₀,K₁,A,D,hK,hK₁,hA,hD,hLog,?_⟩
  intro L d hL hd R M k
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (0:ℝ) < d := by exact_mod_cast hd
  have hdR : (d:ℝ) ≤ R := by
    change (d:ℝ) ≤ (d:ℝ)*L
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hdp.le
  have hR : 1 ≤ R := hd'.trans hdR
  have hRp : 0 < R := by linarith
  have hKR : K₀ ≤ K₀*R := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hR hKp.le
  have hKR1 : 1 ≤ K₀*R := hK.trans hKR
  have hexp : Real.exp (K₀*R) ≤ (M:ℝ) := Nat.le_ceil _
  have hMpos' : 0 < (M:ℝ) := (Real.exp_pos _).trans_le hexp
  have hMpos : 0 < M := by exact_mod_cast hMpos'
  have hMlower : K₀ ≤ (M:ℝ) :=
    hKR.trans ((le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num)).trans
      ((Real.add_one_le_exp (K₀*R)).trans hexp))
  have hM₂ : 2 ≤ M := by
    exact_mod_cast (show (2:ℝ) ≤ M by linarith only [hMlower,hK3])
  have hMmin : Mmin ≤ M := by exact_mod_cast hKM.trans hMlower
  have hexp1 : 1 ≤ Real.exp (K₀*R) := Real.one_le_exp (by linarith)
  have hMupper : (M:ℝ) ≤ 2*Real.exp (K₀*R) := by
    have hh := (Nat.ceil_lt_add_one (Real.exp_nonneg (K₀*R))).le
    change (M:ℝ) ≤ Real.exp (K₀*R)+1 at hh
    exact hh.trans (by linarith only [hexp1])
  have hlogMlo := Real.log_le_log (Real.exp_pos _) hexp
  rw [Real.log_exp] at hlogMlo
  have hlogM0 : 0 ≤ Real.log (M:ℝ) := by linarith only [hlogMlo,hKR1]
  have hlogMhi := Real.log_le_log hMpos' hMupper
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.exp_ne_zero _),Real.log_exp] at hlogMhi
  have hk0 : Ch*Real.log (M:ℝ) ≤ (k:ℝ) := Nat.le_ceil _
  have hlogk : Real.log (M:ℝ) ≤ (k:ℝ) :=
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hCh hlogM0 :
      Real.log (M:ℝ) ≤ Ch*Real.log (M:ℝ)).trans hk0
  have hk3 : 3 ≤ k := by exact_mod_cast (hK3.trans (hKR.trans (hlogMlo.trans hlogk)))
  have hkCs : Cs*(d:ℝ) ≤ (k:ℝ) :=
    (mul_le_mul hKCs hdR hdp.le hKp.le).trans (hlogMlo.trans hlogk)
  have hkupper : (k:ℝ) ≤ Ch*Real.log (M:ℝ)+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hAupper : (k:ℝ) ≤ A*K₀*R := by
    have hExtra : 0 ≤ Ch*Real.log 2+1 := by positivity
    calc
      _ ≤ Ch*Real.log (M:ℝ)+1 := hkupper
      _ ≤ Ch*(Real.log 2+K₀*R)+1 :=
        add_le_add_right (mul_le_mul_of_nonneg_left hlogMhi hCh0) _
      _ = Ch*(K₀*R)+(Ch*Real.log 2+1) := by ring
      _ ≤ Ch*(K₀*R)+(Ch*Real.log 2+1)*(K₀*R) := by
        have hh := mul_le_mul_of_nonneg_left hKR1 hExtra
        rw [mul_one] at hh
        exact add_le_add_left hh _
      _ = A*K₀*R := by dsimp only [A]; ring
  have hth : Real.exp (-K₁*R) ≤ ((8:ℝ)^(2*k))⁻¹ :=
    threshold_exponent_budget hMpos hMupper hCh0 hR hkupper
  refine ⟨hM₂,hMmin,hk3,hkCs,hlogk,hk0,hAupper,hth,?_⟩
  simpa only [mul_assoc] using hend L hL

#print axioms choose_outer_parameters
end CenterCount

-- Source: CenterTailNumeric

namespace CenterCount

theorem exists_potential_tail_cutoff :
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ L : ℝ, 1 ≤ L →
      let q := ⌈Cq*L⌉₊
      0 < q ∧ (q:ℝ) ≤ (Cq+1)*L ∧
        Real.exp L * Real.exp (-(q:ℝ)*Real.log (3/2)/2) ≤ 1/2 := by
  let a := Real.log (3/2:ℝ)
  have ha : 0 < a := Real.log_pos (by norm_num)
  let Cq := 4/a
  have hC : 0 < Cq := by dsimp [Cq]; positivity
  refine ⟨Cq,hC,?_⟩
  intro L hL q
  have hLp : 0 < L := by linarith
  have hq : Cq*L ≤ (q:ℝ) := Nat.le_ceil _
  have hqpos : (0:ℝ) < q := (mul_pos hC hLp).trans_le hq
  refine ⟨by exact_mod_cast hqpos,?_,?_⟩
  · have h := Nat.ceil_lt_add_one (show 0 ≤ Cq*L by positivity)
    have h' : Cq*L+1 ≤ (Cq+1)*L := by
      rw [add_mul,one_mul]
      exact add_le_add_left hL _
    exact h.le.trans h'
  · have hm := mul_le_mul_of_nonneg_right hq ha.le
    have he : Cq*L*a = 4*L := by
      dsimp only [Cq]
      field_simp [ha.ne']
      <;> ring
    rw [he] at hm
    change Real.exp L * Real.exp (-(q:ℝ)*a/2) ≤ 1/2
    rw [← Real.exp_add]
    have ht : L+(-(q:ℝ)*a/2) ≤ -1 := by nlinarith only [hm,hL]
    refine (Real.exp_le_exp.mpr ht).trans ?_
    rw [Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr (by
      have h := Real.add_one_le_exp (1:ℝ)
      norm_num at h
      exact h)

#print axioms exists_potential_tail_cutoff
end CenterCount

-- Source: CenterProjection

namespace CenterCount
open CriticalEntropy

/-- Repeated table coordinates never inflate the strict shattering dimension. -/
theorem table_shattered_projection {A J : Type*} (W : Set (A → ℕ))
    (table : J → A) (T : Finset (J × ℕ))
    (hT : StrictShatters ((fun x : A → ℕ => x ∘ table) '' W) T) :
    ∃ S : Finset (A × ℕ), S.card = T.card ∧
      (∀ t ∈ S, ∃ j ∈ T, j.2 = t.2) ∧ StrictShatters W S := by
  classical
  let proj (j : J × ℕ) : A × ℕ := (table j.1, j.2)
  have hInj : Set.InjOn proj (T : Set (J × ℕ)) := by
    intro j hj k hk heq
    by_contra hn
    obtain ⟨_, ⟨x, hx, rfl⟩, hh⟩ := hT (fun a => decide (a = j))
    have hp := hh j hj
    have hm := hh k hk
    simp only [decide_true, if_true, Function.comp_apply] at hp
    simp [Ne.symm hn] at hm
    have ha : table j.1 = table k.1 := congrArg Prod.fst heq
    have hb : j.2 = k.2 := congrArg (fun p : A × ℕ => p.2) heq
    rw [ha, hb] at hp
    exact (not_lt_of_ge hm.le) hp
  refine ⟨T.image proj, Finset.card_image_of_injOn hInj, ?_, ?_⟩
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨j, hj, rfl⟩
  · intro b
    obtain ⟨_, ⟨x, hx, rfl⟩, hh⟩ := hT (b ∘ proj)
    refine ⟨x, hx, ?_⟩
    intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    exact hh j hj

end CenterCount
#print axioms CenterCount.table_shattered_projection

-- Source: CenterTableDimension

namespace CenterCount
open CriticalEntropy

theorem table_test_card_bounds {N B : ℕ} (hB : 2 ≤ B) :
    N ≤ Fintype.card (Test N B) ∧ Fintype.card (Test N B) ≤ N*B := by
  let f (i : Fin N) : Test N B := (i, ⟨⟨1,by omega⟩,by change 0 < (1 : ℕ); decide⟩)
  have hi : Function.Injective f := fun _ _ he => congrArg Prod.fst he
  have hs : Fintype.card {j : Fin B // 0 < j.val} ≤ B := by
    simpa using Fintype.card_subtype_le (fun j : Fin B => 0 < j.val)
  refine ⟨by simpa using Fintype.card_le_of_injective f hi,?_⟩
  simp only [Test,Fintype.card_prod,Fintype.card_fin]
  exact Nat.mul_le_mul_left N hs

theorem table_strict_dimension {Row : Type*} {m N : ℕ}
    (x : Row → Fin m → ℕ) (table : Fin N → Fin m) (B d : ℕ)
    (hDim : ∀ T : Finset (Fin m × ℕ), (∀ j ∈ T, 0 < j.2 ∧ j.2 < B) →
      StrictShatters (Set.range x) T → T.card ≤ d) :
    ∀ T : Finset (Fin N × ℕ), (∀ j ∈ T, 0 < j.2 ∧ j.2 < B) →
      StrictShatters (Set.range (fun r => x r ∘ table)) T → T.card ≤ d := by
  intro T hT hsh
  have hx : Set.range (fun r : Row => x r ∘ table) =
      (fun w : Fin m → ℕ => w ∘ table) '' Set.range x := by
    ext w
    constructor
    · rintro ⟨r,rfl⟩
      exact ⟨x r,⟨r,rfl⟩,rfl⟩
    · rintro ⟨_,⟨r,rfl⟩,rfl⟩
      exact ⟨r,rfl⟩
  rw [hx] at hsh
  obtain ⟨S,hcard,hThresh,hshS⟩ := table_shattered_projection (Set.range x) table T hsh
  rw [← hcard]
  refine hDim S (fun j hj => ?_) hshS
  obtain ⟨t,ht,he⟩ := hThresh j hj
  exact he ▸ hT t ht

end CenterCount
#print axioms CenterCount.table_test_card_bounds
#print axioms CenterCount.table_strict_dimension

-- Source: CenterPowers

namespace CenterCount

/-- The power on positive reals, using the already shared log/exp API. -/
noncomputable def posPow (x α : ℝ) := Real.exp (α * Real.log x)

theorem pow_self_le {x α : ℝ} (hx : 0 < x) (h' : x ≤ 1) (hα : α ≤ 1) :
    x ≤ posPow x α := by
  have hlog : Real.log x ≤ 0 := Real.log_nonpos hx.le h'
  have hmul := mul_le_mul_of_nonpos_right hα hlog
  rw [one_mul] at hmul
  calc
    x = Real.exp (Real.log x) := (Real.exp_log hx).symm
    _ ≤ posPow x α := Real.exp_le_exp.mpr hmul

theorem posPow_mul {x y α : ℝ} (hx : 0 < x) (hy : 0 < y) :
    posPow (x*y) α = posPow x α * posPow y α := by
  unfold posPow
  rw [Real.log_mul hx.ne' hy.ne', ← Real.exp_add]
  congr 1
  ring

theorem posPow_mono_exp {x a b : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (h : a ≤ b) :
    posPow x b ≤ posPow x a := by
  unfold posPow
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right h (Real.log_nonpos hx.le hx'))

theorem unbalanced_power_gain {p t α : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (ht : 0 < t) (hα : α ≤ 1) (hgain : p ≤ posPow t α / 4) :
    1 + posPow t α / 2 ≤ posPow (1-p) α + posPow ((3/4)*t) α := by
  rw [posPow_mul (by norm_num : (0:ℝ) < 3/4) ht]
  have ha := pow_self_le (show 0 < 1-p by linarith) (show 1-p ≤ 1 by linarith) hα
  have hb := pow_self_le (by norm_num : (0:ℝ) < 3/4) (by norm_num : (3/4:ℝ) ≤ 1) hα
  have hb' := mul_le_mul_of_nonneg_right hb (show 0 ≤ posPow t α by unfold posPow; positivity)
  linarith

theorem balanced_alpha_exists {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1/4 ∧ 3/2 ≤ posPow x α + posPow y α := by
  let L := 1 + |Real.log x| + |Real.log y|
  let c := -(Real.log (3/4))
  have hL : 0 < L := by dsimp [L]; positivity
  have hc : 0 < c := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  let α := min (1/4) (c/L)
  have ha : 0 < α := lt_min (by norm_num) (div_pos hc hL)
  have ha₁ : α ≤ 1/4 := min_le_left _ _
  have ha₂ := (le_div_iff₀ hL).mp (show α ≤ c/L from min_le_right _ _)
  dsimp only [c] at ha₂
  have hx' : 3/4 ≤ posPow x α := by
    unfold posPow
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3/4)]
    apply Real.exp_le_exp.mpr
    have he : -L ≤ Real.log x := by dsimp [L]; linarith [neg_abs_le (Real.log x),abs_nonneg (Real.log y)]
    calc
      _ ≤ -(α*L) := by linarith only [ha₂]
      _ = α*(-L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he ha.le
  have hy' : 3/4 ≤ posPow y α := by
    unfold posPow
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3/4)]
    apply Real.exp_le_exp.mpr
    have he : -L ≤ Real.log y := by dsimp [L]; linarith [neg_abs_le (Real.log y),abs_nonneg (Real.log x)]
    calc
      _ ≤ -(α*L) := by linarith only [ha₂]
      _ = α*(-L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he ha.le
  exact ⟨α,ha,ha₁,by linarith⟩

end CenterCount
#print axioms CenterCount.pow_self_le
#print axioms CenterCount.posPow_mul
#print axioms CenterCount.posPow_mono_exp
#print axioms CenterCount.unbalanced_power_gain
#print axioms CenterCount.balanced_alpha_exists

-- Source: CenterSplitConstants

namespace CenterCount

theorem positive_fourth_pow_quarters {x : ℝ} (hx : 0 < x) :
    posPow (x^4) (1/4) = x ∧ posPow (x^4) (1/2) = x^2 ∧
      posPow (x^4) (3/4) = x^3 := by
  unfold posPow
  rw [Real.log_pow]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (1/4:ℝ)*((4:ℕ)*Real.log x) = Real.log x by push_cast; ring, Real.exp_log hx]
  · rw [show (1/2:ℝ)*((4:ℕ)*Real.log x) = (2:ℕ)*Real.log x by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hx]
  · rw [show (3/4:ℝ)*((4:ℕ)*Real.log x) = (3:ℕ)*Real.log x by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hx]

/-- The balanced/unbalanced dividing value can be chosen before α.
These bounds are the paper's three independent small-bucket constraints. -/
theorem choose_t0_before_alpha (A : ℝ) (hA : 20 ≤ A) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1/(4*A) ∧
      2*A*posPow t₀ (3/4) ≤ 1/4 ∧
      2*A*posPow t₀ (1/2) ≤ 1/2 ∧
      (4*A+2)*posPow t₀ (1/4) ≤ 1/8 := by
  let x := min (1/2) (min (1/(8*A)) (1/(8*(4*A+2))))
  have hAp : 0 < A := by linarith
  have hx : 0 < x := by dsimp [x]; positivity
  have hx₁ : x ≤ 1/2 := min_le_left _ _
  have hx' : x ≤ 1/(8*A) := (min_le_right _ _).trans (min_le_left _ _)
  have hx'' : x ≤ 1/(8*(4*A+2)) := (min_le_right _ _).trans (min_le_right _ _)
  have hxle {n : ℕ} (hn : 1 ≤ n) : x^n ≤ x := by
    simpa only [pow_one] using pow_le_pow_of_le_one hx.le (by linarith : x ≤ 1) hn
  have h₃ := (le_div_iff₀ (show 0 < 8*A by positivity)).mp hx'
  have h₄ := (le_div_iff₀ (show 0 < 8*(4*A+2) by positivity)).mp hx''
  obtain ⟨hQuarter,hHalf,hThree⟩ := positive_fourth_pow_quarters hx
  refine ⟨x^4,by positivity,?_,?_,?_,?_⟩
  · apply (lt_div_iff₀ (show 0 < 4*A by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_right (hxle (by norm_num : 1 ≤ (4:ℕ))) (by positivity : 0 ≤ 4*A)
    nlinarith only [hh,h₃]
  · rw [hThree]
    have hh := mul_le_mul_of_nonneg_left (hxle (by norm_num : 1 ≤ (3:ℕ))) (by positivity : 0 ≤ 2*A)
    nlinarith only [hh,h₃]
  · rw [hHalf]
    have hh := mul_le_mul_of_nonneg_left (hxle (by norm_num : 1 ≤ (2:ℕ))) (by positivity : 0 ≤ 2*A)
    nlinarith only [hh,h₃]
  · rw [hQuarter]
    nlinarith only [h₄]

theorem choose_delta_after_bucket_weights (C₁ C₂ : ℝ) (h₁ : 0 < C₁) (h₂ : 0 < C₂) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ 4*C₁*δ ≤ 1/128 ∧ 2*(C₁/C₂)*δ ≤ 1/8 := by
  let C' := C₁/C₂
  have hC' : 0 < C' := div_pos h₁ h₂
  let δ := min (1/2) (min (1/(512*C₁)) (1/(16*C')))
  have hδp : 0 < δ := by dsimp [δ]; positivity
  have hδ : δ ≤ 1/2 := min_le_left _ _
  have hδ₁ : δ ≤ 1/(512*C₁) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ 1/(16*C') := (min_le_right _ _).trans (min_le_right _ _)
  have h₃ := (le_div_iff₀ (by positivity : 0 < 512*C₁)).mp hδ₁
  have h₄ := (le_div_iff₀ (by positivity : 0 < 16*C')).mp hδ₂
  change δ*(16*(C₁/C₂)) ≤ 1 at h₄
  exact ⟨δ,hδp,by linarith,by nlinarith only [h₃],by nlinarith only [h₄]⟩

end CenterCount
#print axioms CenterCount.positive_fourth_pow_quarters
#print axioms CenterCount.choose_t0_before_alpha
#print axioms CenterCount.choose_delta_after_bucket_weights

-- Source: CenterFixedConstants

namespace CenterCount

structure SplitConstants where
  A : ℝ
  t₀ : ℝ
  Ch : ℝ
  α : ℝ
  δ : ℝ
  Cs : ℝ
  hA : 20 ≤ A
  ht₀ : 0 < t₀
  ht₀' : t₀ < 1/(4*A)
  ht₀B : t₀ < 1
  hT₀₁ : 2*A*posPow t₀ (3/4) ≤ 1/4
  hT₀₂ : 2*A*posPow t₀ (1/2) ≤ 1/2
  hT₀₃ : (4*A+2)*posPow t₀ (1/4) ≤ 1/8
  hCh : 1 ≤ Ch
  hCh₂ : 2 ≤ Ch*Real.log 2
  hPay : 1 ≤ Ch*Real.log (1/(1-t₀))
  hα : 0 < α
  hα' : α ≤ 1/4
  hBalanced : 3/2 ≤ posPow (3*t₀/4) α + posPow (3/8) α
  hδ : 0 < δ
  hδ₁ : 4*(2048/3)*δ ≤ 1/128
  hδ₂ : 2*((2048/3)/((1-Real.exp (-(3/4)*Real.log 2))/256))*δ ≤ 1/8
  hCs : 1 ≤ Cs
  hScale : 2*Real.exp 1 / (Real.log (3/2)/2)^2 ≤ Cs

/-- Fixed choices are made in the source's order; neither the dimensions nor
the final size exponent K₀ are in scope. -/
theorem split_constants_exist : Nonempty SplitConstants := by
  let A : ℝ := 20
  have hA : 20 ≤ A := by norm_num [A]
  obtain ⟨t₀,ht₀,ht₀',hOne,hTwo,hThree⟩ := choose_t0_before_alpha A hA
  have ht₀B : t₀ < 1 := by
    have hh := ht₀'
    norm_num [A] at hh
    linarith
  have hPay₀ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hPay₁ : 0 < Real.log (1/(1-t₀)) := Real.log_pos
    ((one_lt_div (show 0 < 1-t₀ by linarith)).mpr (by linarith))
  let Ch := max 1 (max (2/Real.log 2) (1/Real.log (1/(1-t₀))))
  have hCh : 1 ≤ Ch := le_max_left _ _
  have hCh₂ : 2 ≤ Ch*Real.log 2 :=
    (div_le_iff₀ hPay₀).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hPay : 1 ≤ Ch*Real.log (1/(1-t₀)) :=
    (div_le_iff₀ hPay₁).mp ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨α,hα,hα',hBal⟩ := balanced_alpha_exists (show 0 < 3*t₀/4 by linarith) (by norm_num : (0:ℝ) < 3/8)
  let c₂ := (1-Real.exp (-(3/4)*Real.log 2))/256
  have hc₂ : 0 < c₂ := by
    dsimp [c₂]
    have he := Real.exp_lt_one_iff.mpr (show (-3/4:ℝ)*Real.log 2 < 0 by linarith)
    linarith
  obtain ⟨δ,hδ,_,hδ₁,hδ₂⟩ := choose_delta_after_bucket_weights (2048/3) c₂ (by norm_num) hc₂
  let Cs := max 1 (2*Real.exp 1 / (Real.log (3/2)/2)^2)
  exact ⟨⟨A,t₀,Ch,α,δ,Cs,hA,ht₀,ht₀',ht₀B,hOne,hTwo,hThree,hCh,hCh₂,hPay,
    hα,hα',hBal,hδ,hδ₁,hδ₂,le_max_left _ _,le_max_right _ _⟩⟩

end CenterCount
#print axioms CenterCount.split_constants_exist
