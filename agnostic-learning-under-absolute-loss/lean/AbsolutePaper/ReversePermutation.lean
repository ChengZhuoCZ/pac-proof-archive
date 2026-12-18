import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace AbsolutePAC.Risk
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

def permFiber (suffix : Finset I) (π₀ : Equiv.Perm I) (t i : I) : Finset (Equiv.Perm I) :=
  Finset.univ.filter (fun π => (∀ j ∈ suffix, π j = π₀ j) ∧ π t = i)

def remaining (suffix : Finset I) (π₀ : Equiv.Perm I) : Finset I :=
  Finset.univ \ suffix.image π₀

theorem fiber_mem_remaining {suffix : Finset I} {π₀ π : Equiv.Perm I} {t i : I}
    (ht : t ∉ suffix) (hπ : π ∈ permFiber suffix π₀ t i) : i ∈ remaining suffix π₀ := by
  have hp := (Finset.mem_filter.mp hπ).2
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rintro he
  obtain ⟨j,hj,hj'⟩ := Finset.mem_image.mp he
  have heq : t = j := π.injective (by rw [hp.2,hp.1 j hj,hj'])
  exact ht (heq.symm ▸ hj)

theorem fiber_swap_mem {suffix : Finset I} {π₀ π : Equiv.Perm I} {t i k : I}
    (hi : i ∈ remaining suffix π₀) (hk : k ∈ remaining suffix π₀)
    (hπ : π ∈ permFiber suffix π₀ t i) :
    π.trans (Equiv.swap i k) ∈ permFiber suffix π₀ t k := by
  have hp := (Finset.mem_filter.mp hπ).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,?_⟩
  · intro j hj
    change Equiv.swap i k (π j) = π₀ j
    rw [hp.1 j hj]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨j,hj,h⟩)
    · intro h
      exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_image.mpr ⟨j,hj,h⟩)
  · change Equiv.swap i k (π t) = k
    rw [hp.2,Equiv.swap_apply_left]

def fiberEquiv {suffix : Finset I} {π₀ : Equiv.Perm I} {t i k : I}
    (hi : i ∈ remaining suffix π₀) (hk : k ∈ remaining suffix π₀) :
    {π // π ∈ permFiber suffix π₀ t i} ≃ {π // π ∈ permFiber suffix π₀ t k} where
  toFun π := ⟨π.val.trans (Equiv.swap i k),fiber_swap_mem hi hk π.property⟩
  invFun π := ⟨π.val.trans (Equiv.swap k i),fiber_swap_mem hk hi π.property⟩
  left_inv π := by
    apply Subtype.ext
    ext x
    change Equiv.swap k i (Equiv.swap i k (π.val x)) = _
    rw [Equiv.swap_comm k i,Equiv.swap_apply_self]
  right_inv π := by
    apply Subtype.ext
    ext x
    change Equiv.swap i k (Equiv.swap k i (π.val x)) = _
    rw [Equiv.swap_comm i k,Equiv.swap_apply_self]

theorem next_fiber_card_constant {suffix : Finset I} {π₀ : Equiv.Perm I} {t i k : I}
    (hi : i ∈ remaining suffix π₀) (hk : k ∈ remaining suffix π₀) :
    (permFiber suffix π₀ t i).card = (permFiber suffix π₀ t k).card := by
  have h := Fintype.card_congr (fiberEquiv (t:=t) hi hk)
  simpa using h

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.next_fiber_card_constant

namespace AbsolutePAC.Risk

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

def suffixFiber (suffix : Finset I) (π₀ : Equiv.Perm I) : Finset (Equiv.Perm I) :=
  Finset.univ.filter (fun π => ∀ j ∈ suffix, π j = π₀ j)

theorem sum_suffixFiber (suffix : Finset I) (π₀ : Equiv.Perm I)
    {t : I} (ht : t ∉ suffix) (g : I → ℝ) :
    (∑ π ∈ suffixFiber suffix π₀, g (π t)) =
      ∑ i ∈ remaining suffix π₀, (permFiber suffix π₀ t i).card * g i := by
  classical
  have hMap : ∀ π ∈ suffixFiber suffix π₀, π t ∈ remaining suffix π₀ := by
    intro π hπ
    exact fiber_mem_remaining ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hπ).2,rfl⟩)
  have he := Finset.sum_fiberwise_of_maps_to hMap (fun π : Equiv.Perm I => g (π t))
  rw [← he]
  apply Finset.sum_congr rfl
  intro i hi
  have hF : (suffixFiber suffix π₀).filter (fun π => π t = i) = permFiber suffix π₀ t i := by
    ext π
    simp [suffixFiber,permFiber]
  rw [hF, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro π hπ
  rw [(Finset.mem_filter.mp hπ).2.2]

theorem uniform_next_given_suffix (suffix : Finset I) (π₀ : Equiv.Perm I)
    {t : I} (ht : t ∉ suffix) (g : I → ℝ) :
    (∑ π ∈ suffixFiber suffix π₀, g (π t)) / (suffixFiber suffix π₀).card =
      (∑ i ∈ remaining suffix π₀,g i)/(remaining suffix π₀).card := by
  classical
  let c := (permFiber suffix π₀ t (π₀ t)).card
  have hπ : π₀ ∈ permFiber suffix π₀ t (π₀ t) := by simp [permFiber]
  have hc : 0 < c := Finset.card_pos.mpr ⟨π₀,hπ⟩
  have hre := fiber_mem_remaining ht hπ
  have hsame (i : I) (hi : i ∈ remaining suffix π₀) :
      (permFiber suffix π₀ t i).card = c := next_fiber_card_constant hi hre
  have hh (f : I→ℝ) : (∑ π ∈ suffixFiber suffix π₀, f (π t)) =
      (c:ℝ) * ∑ i ∈ remaining suffix π₀, f i := by
    rw [sum_suffixFiber suffix π₀ ht,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi => by rw [hsame i hi])
  have hn := hh (fun _ => (1:ℝ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hn
  rw [hh g,hn,mul_div_mul_left]
  exact_mod_cast hc.ne'

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.uniform_next_given_suffix
