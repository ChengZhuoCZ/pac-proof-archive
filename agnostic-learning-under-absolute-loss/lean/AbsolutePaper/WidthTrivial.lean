import AbsolutePaper.AbsolutePAC

namespace AbsolutePAC
open scoped BigOperators

variable {I F : Type*} [Fintype I] [DecidableEq I] [Nonempty F]

theorem support_le_radius (v : F → I → ℝ) {R : ℝ}
    (hv : ∀ f i, v f i ∈ Set.Icc (-R) R) (σ : I → Bool) :
    support Finset.univ v σ ≤ (Fintype.card I : ℝ)*R := by
  unfold support
  apply ciSup_le
  intro f
  have hi (i : I) : signReal (σ i) * v f i ≤ R := by
    have hL := (hv f i).1
    have hU := (hv f i).2
    cases h : σ i <;> simp [signReal,h] <;> linarith
  simpa [nsmul_eq_mul] using
    Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hi i)

theorem mean_support_top_scale (v : F → I → ℝ) {R a : ℝ}
    (ha : R ≤ a) (hv : ∀ f i, v f i ∈ Set.Icc (-R) R) :
    (∑ σ : I → Bool, support Finset.univ v σ) / Fintype.card (I → Bool)
      ≤ (Fintype.card I : ℝ)*a := by
  letI : Nonempty (I → Bool) := ⟨fun _ => false⟩
  have hc : 0 < (Fintype.card (I → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hc).2
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (I→Bool))) (fun σ _ =>
    (support_le_radius v hv σ).trans (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)))
  simpa [nsmul_eq_mul,mul_comm] using h

end AbsolutePAC

#print axioms AbsolutePAC.mean_support_top_scale
