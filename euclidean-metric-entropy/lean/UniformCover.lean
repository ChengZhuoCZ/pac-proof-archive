import QuadraticWalk
import WalkContraction
import Distill

namespace CriticalEntropy

open scoped BigOperators

theorem uniformCover_from_law {R Y I : Type*} [Fintype R] [Nonempty R]
    [Fintype Y] [Fintype I] (hI : 0 < Fintype.card I)
    (P : FiniteLaw Y) (x : R → I → ℝ) (y : Y → I → ℝ)
    (A S τ p : ℝ) (hA : 1 ≤ A) (hS : 0 ≤ S)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    (hx : ∀ r i, |x r i| ≤ A) (hy : ∀ z i, |y z i| ≤ A)
    (hmean : ∀ r, p ≤ P.E (fun z => if (nL2 (fun i => x r i-y z i))^2 ≤ S then 1 else 0)) :
    ∃ k : ℕ, 0 < k ∧ (k:ℝ) ≤ 288*A^4/(p^2*τ^2) ∧
      ∃ centers : Fin k → I → ℝ, ∀ r, ∃ j,
        nL2 (fun i => x r i-centers j i) ≤ Real.sqrt S + Real.sqrt τ := by
  let K := 12 * A^2/(p*τ)
  let n := ⌈K^2⌉₊
  let g (z : Y) (r : R) := (nL2 (fun i => x r i-y z i))^2
  let f (z : Y) (r : R) := smoothBall S τ (g z r)
  have hK : 0 < K := by dsimp [K]; positivity
  have hn0 : 0 < n := by
    have hh := Nat.le_ceil (K^2)
    by_contra! hn
    have hzero : n=0 := Nat.eq_zero_of_le_zero hn
    change K^2 ≤ (n:ℝ) at hh
    rw [hzero, Nat.cast_zero] at hh
    nlinarith
  have hK1 : 1 ≤ K := by
    dsimp [K]
    apply (le_div_iff₀ (mul_pos hp hτ)).mpr
    have h1 := mul_le_mul hp1 hτ1 hτ.le (by norm_num : (0:ℝ) ≤ 1)
    nlinarith
  have hbound : (n:ℝ) ≤ 288*A^4/(p^2*τ^2) := by
    have hc := Nat.ceil_lt_add_one (sq_nonneg K)
    have heq : 2*K^2 = 288*A^4/(p^2*τ^2) := by dsimp [K]; field_simp; ring
    rw [← heq]
    nlinarith [show (n:ℝ) < K^2+1 from hc,
      mul_nonneg (sub_nonneg.mpr hK1) (show 0 ≤ K+1 by positivity)]
  have hg : ∀ r, p ≤ P.E (fun z => f z r) := by
    intro r
    refine (hmean r).trans (P.E_mono fun z => ?_)
    by_cases h : g z r ≤ S
    · change (if g z r ≤ S then (1:ℝ) else 0) ≤ smoothBall S τ (g z r)
      rw [if_pos h, smoothBall_eq_one h]
    · change (if g z r ≤ S then (1:ℝ) else 0) ≤ smoothBall S τ (g z r)
      rw [if_neg h]
      exact smoothBall_nonneg S τ (g z r)
  have hcontract := signWalk_contraction P g n (fun _ => 0) (smoothBall S τ) τ⁻¹
    (smoothBall_lip hτ)
  have hquad := signWalk_sqDist_bound P x y A τ⁻¹ (by linarith) (inv_nonneg.mpr hτ.le) hx hy hI n
  have hdev := oneSidedSymmetrization P f n
  have hdev' : supWalk P (fun z r => P.E (fun y => f y r)-f z r) n (fun _ => 0) ≤
      6*τ⁻¹*A^2*Real.sqrt (n:ℝ) := by
    change signWalk P f n (fun _ => 0) ≤ _ at hcontract
    change signWalk P (fun z r => τ⁻¹ * g z r) n (fun _ => 0) ≤ _ at hquad
    linarith
  have hKle : K ≤ Real.sqrt (n:ℝ) := by
    rw [← Real.sqrt_sq hK.le]
    exact Real.sqrt_le_sqrt (Nat.le_ceil (K^2))
  have hstrict : 6*τ⁻¹*A^2*Real.sqrt (n:ℝ) < (n:ℝ)*p := by
    have hsn : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
    have h1 := (div_le_iff₀ (mul_pos hp hτ)).mp hKle
    have h2 : 12*A^2 * Real.sqrt (n:ℝ) ≤ ((n:ℝ)*p)*τ := by
      have h := mul_le_mul_of_nonneg_left h1 hsn.le
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)]
    have h3 : (6*τ⁻¹*A^2*Real.sqrt (n:ℝ))*τ = 6*A^2*Real.sqrt (n:ℝ) := by
      field_simp [hτ.ne']
      <;> ring
    apply (lt_of_mul_lt_mul_right _ hτ.le)
    rw [h3]
    nlinarith [show 0 < A^2*Real.sqrt (n:ℝ) by positivity]
  obtain ⟨l,hl,hcov⟩ := exists_sample_of_small_deviation P f n p hg (hdev'.trans_lt hstrict)
  refine ⟨n,hn0,hbound,fun j => y (l.get (Fin.cast hl.symm j)), ?_⟩
  intro r
  obtain ⟨z,hz,hpos⟩ := hcov r
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hz
  refine ⟨Fin.cast hl j, ?_⟩
  have hgpos := smoothBall_pos_imp hτ hpos
  have hjcast : Fin.cast hl.symm (Fin.cast hl j) = j := Fin.ext rfl
  change nL2 (fun i => x r i - y (l.get (Fin.cast hl.symm (Fin.cast hl j))) i) ≤
    Real.sqrt S + Real.sqrt τ
  rw [hjcast, hj]
  have ht : (nL2 (fun i => x r i-y z i))^2 < (Real.sqrt S+Real.sqrt τ)^2 := by
    dsimp [g] at hgpos
    nlinarith [Real.sq_sqrt hS, Real.sq_sqrt hτ.le,
      mul_nonneg (Real.sqrt_nonneg S) (Real.sqrt_nonneg τ)]
  exact le_of_sq_le_sq ht.le (by positivity)

#print axioms uniformCover_from_law
end CriticalEntropy
