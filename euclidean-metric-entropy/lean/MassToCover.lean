import UniformCover
import BallLaw
import HighMassTarget
import IntegerReduction

namespace CriticalEntropy
open scoped BigOperators

private theorem cover_budget {C B τ : ℝ} {d k : ℕ}
    (hC : 0 < C) (hB : 1 ≤ B) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hd : 0 < d) (hk : 0 < k)
    (h : (k:ℝ) ≤ 288*B^4/((Real.exp (-C*((d:ℝ)*Real.log (Real.exp 1*B/τ))))^2*τ^2)) :
    Real.log (k:ℝ) ≤ (2*C+300)*(d:ℝ)*Real.log (Real.exp 1*B/τ) := by
  let D := (d:ℝ)*Real.log (Real.exp 1*B/τ)
  let p := Real.exp (-C*D)
  have hBn : 0 < B := by linarith
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hLB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hLt : 0 ≤ -Real.log τ := neg_nonneg.mpr (Real.log_nonpos hτ.le hτ1)
  have hlog : Real.log (Real.exp 1*B/τ) = 1+Real.log B-Real.log τ := by
    rw [Real.log_div (by positivity : Real.exp 1*B ≠ 0) hτ.ne',
      Real.log_mul (Real.exp_pos 1).ne' hBn.ne',Real.log_exp]
  have hD1 : 1 ≤ D := by
    dsimp [D]
    rw [hlog]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (show 0 ≤ 1+Real.log B-Real.log τ by linarith)]
  have hDB : Real.log B ≤ D := by
    dsimp [D]
    rw [hlog]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (show 0 ≤ 1+Real.log B-Real.log τ by linarith)]
  have hDT : -Real.log τ ≤ D := by
    dsimp [D]
    rw [hlog]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (show 0 ≤ 1+Real.log B-Real.log τ by linarith)]
  have hkp := Real.log_le_log (show 0 < (k:ℝ) by exact_mod_cast hk) h
  change Real.log (k:ℝ) ≤ Real.log (288*B^4/(p^2*τ^2)) at hkp
  have hp : 0 < p := Real.exp_pos _
  rw [Real.log_div (by positivity : (288:ℝ)*B^4 ≠ 0) (by positivity : p^2*τ^2 ≠ 0),
    Real.log_mul (by norm_num : (288:ℝ) ≠ 0) (by positivity : B^4 ≠ 0),
    Real.log_mul (by positivity : p^2 ≠ 0) (by positivity : τ^2 ≠ 0),
    Real.log_pow, Real.log_pow, Real.log_pow] at hkp
  have hLP : Real.log p = -C*D := Real.log_exp _
  rw [hLP] at hkp
  have h288 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 288 by norm_num)
  rw [mul_assoc]
  change _ ≤ (2*C+300)*D
  norm_num at hkp h288
  nlinarith only [hkp,h288,hDB,hDT,hD1]

/-- Distributional mass implies the integer covering proposition, at the stated exact radius. -/
theorem integerCover_of_highMass (h : HighMassTarget) : IntegerCoverTarget := by
  classical
  obtain ⟨C,hC,h⟩ := h
  refine ⟨2*C+300, by linarith, ?_⟩
  intro ι hιinst hι B d hB hd W hW hbound hdim τ hτ hτ'
  let m := Fintype.card ι
  let e : ι ≃ Fin m := Fintype.equivFin ι
  let R := {v : ι → ℕ // v ∈ W}
  let injection (r : R) (i : ι) : Fin (B+1) := ⟨r.val i, Nat.lt_succ_of_le (hbound _ r.property i)⟩
  have hinj : Function.Injective injection := by
    intro x y hxy
    apply Subtype.ext
    funext i
    simpa [injection] using congrArg (fun f => (f i).val) hxy
  letI : Finite R := Finite.of_injective _ hinj
  letI : Fintype R := Fintype.ofFinite _
  letI : Nonempty R := by obtain ⟨v,hv⟩ := hW; exact ⟨⟨v,hv⟩⟩
  let x (r : R) (i : Fin m) := r.val (e.symm i)
  have hx (r : R) (i : Fin m) : x r i ≤ B := hbound _ r.property _
  have hdim' (T : Finset (Fin m × ℕ)) (hT : StrictShatters (Set.range x) T) : T.card ≤ d := by
    let tEquiv : (Fin m × ℕ) ≃ (ι × ℕ) := e.symm.prodCongr (Equiv.refl _)
    let U := T.map tEquiv.toEmbedding
    have hs : StrictShatters W U := by
      intro b
      obtain ⟨_,⟨r,rfl⟩,hr⟩ := hT (fun t => b (tEquiv t))
      refine ⟨r.val,r.property,?_⟩
      intro t ht
      obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp ht
      exact hr s hs
    have ht0 : ∀ t ∈ U, 1 ≤ t.2 ∧ t.2 < B := by
      intro t ht
      obtain ⟨v,hv,hvsign⟩ := hs (fun _ => true)
      obtain ⟨w,hw,hwsign⟩ := hs (fun _ => false)
      have hlow : w t.1 < t.2 := by simpa using hwsign t ht
      have hhi : t.2 < v t.1 := by simpa using hvsign t ht
      exact ⟨by omega, hhi.trans_le (hbound _ hv _)⟩
    simpa [U] using hdim U ht0 hs
  let D := (d:ℝ)*Real.log (Real.exp 1*(B:ℝ)/τ)
  let p := Real.exp (-C*D)
  let S := 1/4+2*τ
  let xr (r : R) (i : Fin m) : ℝ := x r i
  have hA : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hbox (r : R) (i : Fin m) : 0 ≤ xr r i ∧ xr r i ≤ (B:ℝ) :=
    ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (hx r i)⟩
  have hτ1 : τ ≤ 1 := by linarith
  have hp1 : p ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hL : 0 ≤ Real.log (Real.exp 1*(B:ℝ)/τ) := by
      apply Real.log_nonneg
      apply (le_div_iff₀ hτ).mpr
      rw [one_mul]
      have h1 : (1:ℝ) ≤ Real.exp 1 := by simpa using Real.exp_le_exp.mpr (show (0:ℝ) ≤ 1 by norm_num)
      nlinarith
    have hD : 0 ≤ D := mul_nonneg (Nat.cast_nonneg d) hL
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC.le) hD
  have hmass (μ : FiniteLaw R) : ∃ z : Fin m → ℝ,
      p ≤ μ.E (fun r => if (nL2 (fun i => xr r i-z i))^2 ≤ S then 1 else 0) := by
    obtain ⟨z,hz⟩ := h R m B d hι hB hd x hx hdim' τ hτ hτ' μ
    refine ⟨z, ?_⟩
    change p ≤ μ.mass (Finset.univ.filter (fun r =>
      (nL2 (fun i => xr r i-z i))^2 ≤ S)) at hz
    rw [← μ.mass_indicator] at hz
    simpa using hz
  obtain ⟨Y, hY, y, P, hy, hcenter⟩ :=
    finite_ball_law xr (show (0:ℝ) ≤ B by linarith) hbox hmass
  letI : Fintype Y := hY
  obtain ⟨k,hk,hcard,centers,hcover⟩ := uniformCover_from_law
    (show 0 < Fintype.card (Fin m) by simpa [m] using hι)
    P xr y (B:ℝ) S τ p hA (by dsimp [S]; positivity) hτ hτ1 (Real.exp_pos _) hp1
    (fun r i => by rw [abs_of_nonneg (hbox r i).1]; exact (hbox r i).2) hy hcenter
  refine ⟨k,hk,⟨fun j i => centers j (e i),?_⟩, cover_budget hC hA hτ hτ1 hd hk hcard⟩
  intro v hv
  obtain ⟨j,hj⟩ := hcover ⟨v,hv⟩
  refine ⟨j,?_⟩
  have hnorm : nL2 (fun i => (v i:ℝ) - centers j (e i)) =
      nL2 (fun i => xr ⟨v,hv⟩ i - centers j i) := by
    unfold nL2
    congr 1
    rw [Fintype.card_fin]
    congr 1
    simpa [xr,x] using e.sum_comp (fun i => (xr ⟨v,hv⟩ i - centers j i)^2)
  rw [hnorm]
  exact hj

#print axioms integerCover_of_highMass
end CriticalEntropy
