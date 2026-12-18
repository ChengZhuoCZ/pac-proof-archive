import AbsolutePaper.SingleScaleWidth

namespace AbsolutePAC
open scoped BigOperators

variable {F X : Type*} [Nonempty F]

theorem empirical_le_comparator {m : ℕ} (v : F → Fin m → ℝ) (y : Fin m → ℝ)
    (f : F) : empirical Finset.univ v y ≤ ∑ i, |v f i-y i| := by
  unfold empirical
  apply ciInf_le _ f
  refine ⟨0, ?_⟩
  rintro _ ⟨g,rfl⟩
  exact Finset.sum_nonneg fun i _ => abs_nonneg _

theorem deterministic_single_scale_loo (m : ℕ) (hm : 0 < m)
    (f : F → X → ℝ) (x : Fin m → X) (y : Fin m → ℝ)
    {R a : ℝ} (ha : 0 < a)
    (hf : ∀ θ i, f θ (x i) ∈ Set.Icc (-R) R) (d : ℕ)
    (hfat : ∀ xs : Fin (d+1) → X, ¬ Threshold.ListFatShatters f xs a)
    (g : F) :
    (∑ i, |averagedPrediction R (fun θ j => f θ (x j)) y i-y i|) -
      (∑ i, |f g (x i)-y i|) ≤
      (m:ℝ)*a + max (R-a) 0 * (Partial.chainConstant*Real.sqrt ((m:ℝ)*d)) := by
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hd := averagedPrediction_regret_upper R (fun θ i => f θ (x i)) hf y
  have hwidth := Threshold.rademacher_width_single_scale f x ha hf d hfat
  have hcomp := empirical_le_comparator (fun θ i => f θ (x i)) y g
  exact (sub_le_sub_left hcomp _).trans (hd.trans (by simpa using hwidth))

end AbsolutePAC

#print axioms AbsolutePAC.deterministic_single_scale_loo

namespace AbsolutePAC
open scoped BigOperators

variable {F X : Type*} [Nonempty F]

theorem seeded_mean_regret_le_width {m : ℕ} (R : ℝ) (v : F → Fin m → ℝ)
    (hf : ∀ f i, v f i ∈ Set.Icc (-R) R) (y : Fin m → ℝ) :
    (∑ i, (∑ w : Seed m, |seededPrediction R v y i w-y i|)/Fintype.card (Seed m)) -
      empirical Finset.univ v y ≤ width v := by
  rw [← Finset.sum_div,total_seeds_loss]
  let K : ℝ := Fintype.card (Fin m→Bool)
  let P : ℝ := Fintype.card (Equiv.Perm (Fin m))
  have hk : 0 < K := by
    letI : Nonempty (Fin m→Bool) := ⟨fun _ => false⟩
    dsimp [K]
    exact_mod_cast Fintype.card_pos
  have hp : 0 < P := by
    letI : Nonempty (Equiv.Perm (Fin m)) := ⟨Equiv.refl _⟩
    dsimp [P]
    exact_mod_cast Fintype.card_pos
  have hprod : (Fintype.card (Seed m) : ℝ) = P*K := by simp [Seed,P,K]
  have hh := sum_perm_regret R v hf y
  change _ ≤ P*(K*empirical Finset.univ v y + ∑ s : Fin m→Bool, support _ v s) at hh
  apply (sub_le_iff_le_add).mpr
  rw [hprod]
  apply (div_le_iff₀ (mul_pos hp hk)).mpr
  refine hh.trans_eq ?_
  unfold width
  change P * (K * empirical Finset.univ v y + _) = (_/K + empirical Finset.univ v y)*(P*K)
  field_simp
  <;> ring

theorem randomized_single_scale_loo (m : ℕ) (hm : 0 < m)
    (f : F → X → ℝ) (x : Fin m → X) (y : Fin m → ℝ)
    {R a : ℝ} (ha : 0 < a)
    (hf : ∀ θ i, f θ (x i) ∈ Set.Icc (-R) R) (d : ℕ)
    (hfat : ∀ xs : Fin (d+1) → X, ¬ Threshold.ListFatShatters f xs a)
    (g : F) :
    (∑ i, (∑ w : Seed m, |seededPrediction R (fun θ j => f θ (x j)) y i w-y i|)/
      Fintype.card (Seed m)) - (∑ i, |f g (x i)-y i|) ≤
      (m:ℝ)*a + max (R-a) 0 * (Partial.chainConstant*Real.sqrt ((m:ℝ)*d)) := by
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hd := seeded_mean_regret_le_width R (fun θ i => f θ (x i)) hf y
  have hwidth := Threshold.rademacher_width_single_scale f x ha hf d hfat
  have hcomp := empirical_le_comparator (fun θ i => f θ (x i)) y g
  exact (sub_le_sub_left hcomp _).trans (hd.trans (by simpa [width] using hwidth))

end AbsolutePAC

#print axioms AbsolutePAC.randomized_single_scale_loo
