import AbsolutePaper.ReversePermutation
import Mathlib.Data.Finset.Sort

namespace AbsolutePAC.Risk

variable {N : ℕ}

def prefixPositions (k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun i => i.val < k)

def suffixPositions (k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun i => k ≤ i.val)

theorem prefixPositions_card {k : ℕ} (hk : k ≤ N) :
    (prefixPositions (N:=N) k).card = k := by
  have h : prefixPositions (N:=N) k =
      (Finset.univ : Finset (Fin k)).map ⟨Fin.castLE hk,Fin.castLE_injective hk⟩ := by
    ext i
    simp only [prefixPositions,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun hi => ⟨⟨i.val,hi⟩,Fin.ext rfl⟩,fun ⟨j,hj⟩ => hj ▸ j.isLt⟩
  rw [h,Finset.card_map,Finset.card_univ,Fintype.card_fin]

def prefixSet (π : Equiv.Perm (Fin N)) (k : ℕ) : Finset (Fin N) :=
  (prefixPositions k).map π.toEmbedding

theorem mem_prefixSet (π : Equiv.Perm (Fin N)) (k : ℕ) (i : Fin N) :
    i ∈ prefixSet π k ↔ (π.symm i).val < k := by
  simp only [prefixSet,Finset.mem_map,Equiv.coe_toEmbedding,prefixPositions,
    Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun ⟨j,hj,he⟩ => (π.symm_apply_eq.mpr he.symm) ▸ hj,
    fun h => ⟨π.symm i,h,π.apply_symm_apply i⟩⟩

theorem prefixSet_card (π : Equiv.Perm (Fin N)) {k : ℕ} (hk : k ≤ N) :
    (prefixSet π k).card = k := by simp [prefixSet,prefixPositions_card hk]

theorem remaining_is_prefix (π : Equiv.Perm (Fin N)) (k : ℕ) :
    remaining (suffixPositions k) π = prefixSet π k := by
  ext i
  rw [mem_prefixSet]
  constructor
  · intro hi
    apply Nat.lt_of_not_ge
    intro hn
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨π.symm i,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩,π.apply_symm_apply i⟩)
  · intro hi
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro hs
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hs
    have hj' := (Finset.mem_filter.mp hj).2
    rw [← he,π.symm_apply_apply] at hi
    exact (not_le_of_gt hi) hj'

theorem prefixSet_erase (π : Equiv.Perm (Fin N)) (t : Fin N) :
    (prefixSet π (t.val+1)).erase (π t) = prefixSet π t.val := by
  ext i
  rw [Finset.mem_erase,mem_prefixSet,mem_prefixSet]
  have he : i ≠ π t ↔ (π.symm i).val ≠ t.val := by
    constructor
    · intro hi hh
      exact hi ((π.symm_apply_eq.mp (Fin.ext hh)))
    · intro hi hh
      exact hi (by rw [hh,π.symm_apply_apply])
  rw [he]
  omega

def sortedPrefix (π : Equiv.Perm (Fin N)) {k : ℕ} (hk : k ≤ N) :
    Fin k ≃ {i // i ∈ prefixSet π k} :=
  ((prefixSet π k).orderIsoOfFin (prefixSet_card π hk)).toEquiv

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.remaining_is_prefix
#print axioms AbsolutePAC.Risk.prefixSet_erase
