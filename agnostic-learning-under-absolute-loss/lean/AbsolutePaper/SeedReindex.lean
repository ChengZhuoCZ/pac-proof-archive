import AbsolutePaper.AbsolutePAC

namespace AbsolutePAC
open scoped BigOperators
variable {F : Type*} [Nonempty F] {m : ℕ}

def pushSeed (e : Equiv.Perm (Fin m)) : Seed m ≃ Seed m where
  toFun u := (u.1.trans e,u.2)
  invFun u := (u.1.trans e.symm,u.2)
  left_inv u := by
    apply Prod.ext
    · exact Equiv.ext fun j => e.symm_apply_apply (u.1 j)
    · rfl
  right_inv u := by
    apply Prod.ext
    · exact Equiv.ext fun j => e.apply_symm_apply (u.1 j)
    · rfl

theorem seededPrediction_reindex (R : ℝ) (v : F → Fin m → ℝ) (y : Fin m → ℝ)
    (e : Equiv.Perm (Fin m)) (i : Fin m) (u : Seed m) :
    seededPrediction R (fun θ j => v θ (e j)) (y ∘ e) i u =
      seededPrediction R v y (e i) (pushSeed e u) := by
  simp [seededPrediction,pushSeed,Function.comp_def]

theorem seeded_mean_loss_reindex (R : ℝ) (v : F → Fin m → ℝ) (y : Fin m → ℝ)
    (e : Equiv.Perm (Fin m)) (i : Fin m) :
    (∑ u : Seed m, |seededPrediction R (fun θ j => v θ (e j)) (y ∘ e) i u-y (e i)|) =
      ∑ u : Seed m, |seededPrediction R v y (e i) u-y (e i)| := by
  simp_rw [seededPrediction_reindex]
  exact Equiv.sum_comp (pushSeed e) (fun u => |seededPrediction R v y (e i) u-y (e i)|)

end AbsolutePAC

#print axioms AbsolutePAC.seeded_mean_loss_reindex
