import FiniteLaw
import Mathlib.Topology.Order.Compact

namespace CriticalEntropy
open scoped BigOperators

private theorem positivePart_sq_perturb (a b : ℝ) :
    (max 0 (a+b))^2 ≤ (max 0 a)^2+2*(max 0 a)*b+b^2 := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_left ha]
    rcases le_total (a+b) 0 with hab | hab
    · rw [max_eq_left hab]
      nlinarith
    · rw [max_eq_right hab]
      have hba : a+b ≤ b := by linarith
      simpa using pow_le_pow_left₀ hab hba 2
  · rw [max_eq_right ha]
    rcases le_total (a+b) 0 with hab | hab
    · rw [max_eq_left hab]
      nlinarith [sq_nonneg (a+b)]
    · rw [max_eq_right hab]
      ring_nf
      exact le_rfl

private def LawSimplex (Y : Type*) [Fintype Y] : Set (Y → ℝ) :=
  {q | (∀ y, 0 ≤ q y) ∧ ∑ y, q y = 1}

private theorem simplex_single {Y : Type*} [Fintype Y] [DecidableEq Y] (y : Y) :
    Pi.single y (1:ℝ) ∈ LawSimplex Y := by
  refine ⟨?_, by simp⟩
  intro z
  simp only [Pi.single_apply]
  split <;> norm_num

private theorem simplex_compact (Y : Type*) [Fintype Y] : IsCompact (LawSimplex Y) := by
  have hbox : IsCompact {q : Y → ℝ | ∀ y, q y ∈ Set.Icc (0:ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  refine hbox.of_isClosed_subset ?_ ?_
  · have he : LawSimplex Y =
        (⋂ y : Y, {q : Y → ℝ | 0 ≤ q y}) ∩ {q : Y → ℝ | ∑ y, q y = 1} := by
      ext q
      simp [LawSimplex]
    rw [he]
    exact (isClosed_iInter fun y => isClosed_le continuous_const (continuous_apply y)).inter
      (isClosed_eq (continuous_finset_sum _ fun y _ => continuous_apply y) continuous_const)
  · intro q hq y
    exact ⟨hq.1 y, (Finset.single_le_sum (fun j _ => hq.1 j) (Finset.mem_univ y)).trans_eq hq.2⟩

/-- Finite minimax in the required direction.  The separating row strategy is
obtained by minimizing the squared nonnegative shortfalls of the column mixture. -/
theorem finiteMinimax {R Y : Type*} [Fintype R] [Nonempty R] [Fintype Y]
    (a : R → Y → ℝ) (p : ℝ)
    (h : ∀ μ : FiniteLaw R, ∃ y : Y, p ≤ μ.E (fun r => a r y)) :
    ∃ ν : FiniteLaw Y, ∀ r : R, p ≤ ν.E (a r) := by
  classical
  let r₀ := Classical.choice (inferInstance : Nonempty R)
  let e (y : Y) : Y → ℝ := Pi.single y 1
  obtain ⟨y₀, _⟩ := h ⟨Pi.single r₀ 1,
    (simplex_single r₀).1, (simplex_single r₀).2⟩
  let v (q : Y → ℝ) (r : R) := ∑ y, q y*a r y
  let F (q : Y → ℝ) := ∑ r, (max 0 (p-v q r))^2
  have hv (r : R) : Continuous (fun q => v q r) := by
    unfold v
    fun_prop
  have hF : Continuous F := by
    unfold F
    fun_prop
  obtain ⟨q, hq, hmin⟩ := (simplex_compact Y).exists_isMinOn
    ⟨e y₀, simplex_single y₀⟩ hF.continuousOn
  let ν : FiniteLaw Y := ⟨q, hq.1, hq.2⟩
  refine ⟨ν, ?_⟩
  by_contra! hfail
  obtain ⟨r₁, hr₁⟩ := hfail
  change v q r₁ < p at hr₁
  let w (r : R) := max 0 (p-v q r)
  have hw (r : R) : 0 ≤ w r := le_max_left _ _
  have hw₁ : 0 < w r₁ := (sub_pos.mpr hr₁).trans_le (le_max_right _ _)
  let W : ℝ := ∑ r, w r
  have hW : 0 < W := hw₁.trans_le (Finset.single_le_sum (fun r _ => hw r) (Finset.mem_univ _))
  let μ : FiniteLaw R := ⟨fun r => w r / W, fun r => div_nonneg (hw r) hW.le,
    by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ hW.ne'⟩
  obtain ⟨y,hweak⟩ := h μ
  have hweak' : p*W ≤ ∑ r, w r * a r y := by
    apply (le_div_iff₀ hW).mp
    change p ≤ ∑ r, (w r / W)*a r y at hweak
    have he (r : R) : (w r / W)*a r y = (w r*a r y)*W⁻¹ := by
      rw [div_eq_mul_inv]
      ring
    simp_rw [he, ← Finset.sum_mul] at hweak
    simpa only [div_eq_mul_inv] using hweak
  let g (r : R) := a r y-v q r
  let G : ℝ := ∑ r, w r*g r
  have hG : 0 < G := by
    have hdiff : (∑ r, w r*(p-v q r)) = ∑ r, (w r)^2 := by
      apply Finset.sum_congr rfl
      intro r _
      rcases le_total (p-v q r) 0 with hr | hr
      · simp [w, max_eq_left hr]
      · simp only [w, max_eq_right hr, pow_two]
    have hpos : 0 < ∑ r, (w r)^2 := (pow_pos hw₁ 2).trans_le
      (Finset.single_le_sum (fun r _ => sq_nonneg (w r)) (Finset.mem_univ _))
    have h2 : (∑ r, w r*(p-v q r)) ≤ G := by
      simp only [G,g,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
      nlinarith
    exact hpos.trans_le (hdiff ▸ h2)
  let D : ℝ := ∑ r, (g r)^2
  have hD : 0 ≤ D := Finset.sum_nonneg fun r _ => sq_nonneg (g r)
  let t := min 1 (G/(D+1))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hG (by linarith))
  have ht₁ : t ≤ 1 := min_le_left _ _
  have htD : t*(D+1) ≤ G := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  let q' : Y → ℝ := (1-t) • q+t • e y
  have he : e y ∈ LawSimplex Y := simplex_single y
  have hq' : q' ∈ LawSimplex Y := by
    refine ⟨fun j => add_nonneg (mul_nonneg (sub_nonneg.mpr ht₁) (hq.1 j))
      (mul_nonneg ht.le (he.1 j)), ?_⟩
    simp only [q', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hq.2, he.2, mul_one]
    ring
  have hv' (r : R) : p-v q' r = (p-v q r)+(-t*g r) := by
    have hz : (∑ j, e y j * a r j) = a r y := by
      simp [e, Pi.single_apply, Finset.sum_ite_eq']
    simp only [v,q',Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib,mul_assoc,
      ← Finset.mul_sum]
    rw [hz]
    dsimp [g, v]
    ring
  have hF' : F q' ≤ F q - 2*t*G+t^2*D := by
    unfold F
    simp_rw [hv']
    calc
      ∑ r, max 0 (p-v q r + (-t)*g r)^2 ≤
        ∑ r, ((w r)^2+2*w r*(-t*g r)+(-t*g r)^2) :=
        Finset.sum_le_sum fun r _ => positivePart_sq_perturb _ _
      _ = (∑ r, (w r)^2) - 2*t*G+t^2*D := by
        simp_rw [show ∀ r, 2*w r*(-t*g r) = (-2*t)*(w r*g r) by intro; ring,
          show ∀ r, (-t*g r)^2 = t^2*(g r)^2 by intro; ring,
          Finset.sum_add_distrib, ← Finset.mul_sum]
        dsimp [G,D]
        ring
  have := hmin hq'
  have hlt : F q' < F q := by
    nlinarith [mul_le_mul_of_nonneg_left htD ht.le, mul_pos ht hG, sq_nonneg t]
  exact (not_le_of_gt hlt) this

#print axioms finiteMinimax
end CriticalEntropy
