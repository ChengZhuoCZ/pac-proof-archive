import AbsolutePaper.RiskLearnerCore

namespace AbsolutePAC.Risk
open scoped BigOperators
variable {F X : Type*} [Nonempty F] [MeasurableSpace X]

theorem pathPrediction_bounded {m : ℕ} (v : F → Fin m → ℝ) (labels : Fin m → ℝ)
    {R : ℝ} (hf : ∀ f i, v f i ∈ Set.Icc (-R) R) (i : Fin m) (s : Fin m → Bool) :
    pathPrediction R v labels i s ∈ Set.Icc (-R) R := by
  unfold pathPrediction
  simp only [empirical_update Finset.univ (Finset.mem_univ i)]
  exact endpoint_prediction_bounded _ _
    (fun f => Finset.sum_nonneg fun j _ => abs_nonneg _) (fun f => hf f i)

theorem seededPrediction_bounded {m : ℕ} (v : F → Fin m → ℝ) (labels : Fin m → ℝ)
    {R : ℝ} (hf : ∀ f i, v f i ∈ Set.Icc (-R) R) (i : Fin m) (u : Seed m) :
    seededPrediction R v labels i u ∈ Set.Icc (-R) R :=
  pathPrediction_bounded _ _ (fun f i => hf f (u.1 i)) _ _

theorem finite_average_in_Icc {T : Type*} [Fintype T] [Nonempty T] {v : T → ℝ} {R : ℝ}
    (h : ∀ t, v t ∈ Set.Icc (-R) R) :
    ((∑ t, v t)/Fintype.card T) ∈ Set.Icc (-R) R := by
  have hc : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  constructor
  · apply (le_div_iff₀ hc).mpr
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset T)) (fun t _ => (h t).1)
    simpa [nsmul_eq_mul,mul_comm] using hh
  · apply (div_le_iff₀ hc).mpr
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset T)) (fun t _ => (h t).2)
    simpa [nsmul_eq_mul,mul_comm] using hh

theorem prefixSeedPrediction_bounded {n : ℕ} (f : F→X→ℝ) {R : ℝ}
    (hf : ∀ θ x, f θ x ∈ Set.Icc (-R) R) (u : Seed (n+1)) (z : Fin n→X×ℝ) (x : X) :
    prefixSeedPrediction f R u z x ∈ Set.Icc (-R) R := by
  unfold prefixSeedPrediction
  exact seededPrediction_bounded (m:=n+1) (fun θ i => f θ ((appendQuery z x i).1))
    (fun i => (appendQuery z x i).2) (fun θ i => hf θ _) (Fin.last n) u

theorem randomizedLearner_bounded {n : ℕ} (f : F → X → ℝ) {R : ℝ}
    (hf : ∀ θ x, f θ x ∈ Set.Icc (-R) R) (u : PrefixSeeds n) (z : Fin n → X×ℝ) (x : X) :
    randomizedLearner f R u z x ∈ Set.Icc (-R) R := by
  have h (t : Fin (n+1)) : prefixSeedPrediction f R (u t) (takePrefix z t) x ∈ Set.Icc (-R) R :=
    prefixSeedPrediction_bounded f hf (u t) (takePrefix z t) x
  simpa [randomizedLearner,Nat.cast_succ] using finite_average_in_Icc h

theorem deterministicLearner_bounded {n : ℕ} (f : F → X → ℝ) {R : ℝ}
    (hf : ∀ θ x, f θ x ∈ Set.Icc (-R) R) (z : Fin n → X×ℝ) (x : X) :
    deterministicLearner f R z x ∈ Set.Icc (-R) R := by
  have h (t : Fin (n+1)) : prefixMeanPrediction f R (takePrefix z t) x ∈ Set.Icc (-R) R := by
    letI : Nonempty (Seed (t.val+1)) := ⟨(Equiv.refl _,fun _ => false)⟩
    exact finite_average_in_Icc (fun w => seededPrediction_bounded _ _ (fun θ j => hf θ _) _ w)
  simpa [deterministicLearner,Nat.cast_succ] using finite_average_in_Icc h

theorem absolute_loss_difference_bound {p q y R : ℝ}
    (hp : p ∈ Set.Icc (-R) R) (hq : q ∈ Set.Icc (-R) R) :
    |p-y| - |q-y| ∈ Set.Icc (-(2*R)) (2*R) := by
  have hpq : |p-q| ≤ 2*R := by
    rw [abs_le]
    constructor <;> linarith [hp.1,hp.2,hq.1,hq.2]
  have h₁ : |p-y| ≤ |p-q|+|q-y| := by
    rw [show p-y = (p-q)+(q-y) by ring]
    exact abs_add_le _ _
  have h₂ : |q-y| ≤ |p-q|+|p-y| := by
    rw [show q-y = (q-p)+(p-y) by ring]
    simpa [abs_sub_comm] using abs_add_le (q-p) (p-y)
  constructor <;> linarith

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.randomizedLearner_bounded
#print axioms AbsolutePAC.Risk.deterministicLearner_bounded
#print axioms AbsolutePAC.Risk.absolute_loss_difference_bound
