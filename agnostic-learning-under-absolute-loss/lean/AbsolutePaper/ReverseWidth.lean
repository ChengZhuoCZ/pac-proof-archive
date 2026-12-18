import AbsolutePaper.WidthLOO
import AbsolutePaper.ReversePermutation

namespace AbsolutePAC.Risk
open scoped BigOperators
variable {I F X : Type*} [Fintype I] [DecidableEq I] [Nonempty F]

/-- The reverse exposure mean on a fixed design and a fixed suffix. The current query
is uniformly distributed among remaining indices, and its separately averaged seed
is the genuine randomized seed (the loss is inside the expectation). -/
theorem reverse_width_bound (suffix : Finset I) (π₀ : Equiv.Perm I)
    {t : I} (ht : t ∉ suffix) (m : ℕ) (hm : 0 < m)
    (e : Fin m ≃ {i // i ∈ remaining suffix π₀})
    (f : F → X → ℝ) (x : I → X) (y : I → ℝ)
    {R a : ℝ} (ha : 0 < a) (hf : ∀ θ i, f θ (x i) ∈ Set.Icc (-R) R)
    (d : ℕ) (hfat : ∀ xs : Fin (d+1) → X, ¬ Threshold.ListFatShatters f xs a)
    (g : F) (D : I → ℝ)
    (hD : ∀ j : Fin m,
      D (e j).val = (∑ u : Seed m,
        |seededPrediction R (fun θ k => f θ (x (e k).val)) (fun k => y (e k).val) j u
          - y (e j).val|)/Fintype.card (Seed m) - |f g (x (e j).val)-y (e j).val|) :
    (∑ π ∈ suffixFiber suffix π₀, D (π t)) / (suffixFiber suffix π₀).card ≤
      a + max (R-a) 0 * (Partial.chainConstant*Real.sqrt ((m:ℝ)*d)) / m := by
  rw [uniform_next_given_suffix suffix π₀ ht]
  have hc := Fintype.card_congr e
  have hc' : m = (remaining suffix π₀).card := by simpa using hc
  rw [← hc']
  have hsum : (∑ i ∈ remaining suffix π₀,D i) = ∑ j : Fin m,D (e j).val := by
    rw [← Finset.sum_attach]
    exact (Equiv.sum_comp e (fun i => D i.val)).symm
  rw [hsum]
  simp_rw [hD]
  rw [Finset.sum_sub_distrib]
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  apply (div_le_iff₀ hm').mpr
  refine (randomized_single_scale_loo m hm f (fun j => x (e j).val)
    (fun j => y (e j).val) ha (fun θ j => hf θ (e j).val) d hfat g).trans_eq ?_
  field_simp
  <;> ring

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.reverse_width_bound
