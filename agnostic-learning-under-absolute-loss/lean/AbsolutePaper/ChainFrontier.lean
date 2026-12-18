import AbsolutePaper.ChainPath

namespace AbsolutePAC.Partial

variable {Ω : Type*} [DecidableEq Ω]

def taggedFrontier (Q : ℕ → (C : Finset Ω) → CellPartition C)
    (stop : ℕ → Finset Ω → Prop) [∀ j C, Decidable (stop j C)] :
    ℕ → ℕ → Finset Ω → List (ℕ × Finset Ω)
  | 0, j, C => [(j,C)]
  | n+1, j, C => if stop j C then [(j,C)]
    else (Q j C).cells.flatMap (taggedFrontier Q stop n (j+1))

theorem taggedFrontier_partition (Q : ℕ → (C : Finset Ω) → CellPartition C)
    (stop : ℕ → Finset Ω → Prop) [∀ j C, Decidable (stop j C)] :
    ∀ n j C, C.Nonempty →
    (((taggedFrontier Q stop n j C).map Prod.snd).Pairwise Disjoint) ∧
      (∀ x, x ∈ C ↔ ∃ z ∈ taggedFrontier Q stop n j C, x ∈ z.2) ∧
      (∀ z ∈ taggedFrontier Q stop n j C, z.2.Nonempty) := by
  intro n
  induction n with
  | zero =>
    intro j C hC
    simp [taggedFrontier,hC]
  | succ n ih =>
    intro j C hC
    by_cases h : stop j C
    · simp [taggedFrontier,h,hC]
    simp only [taggedFrontier,h,if_false,List.map_flatMap]
    have hs (D : Finset Ω) (hd : D ∈ (Q j C).cells) :=
      ih (j+1) D ((Q j C).nonempty D hd)
    refine ⟨?_,?_,?_⟩
    · rw [List.pairwise_flatMap]
      refine ⟨fun D hD => (hs D hD).1, List.Pairwise.imp_of_mem ?_ (Q j C).disjoint⟩
      intro B D hB hD hd BC hBC DC hDC
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hBC
      obtain ⟨d,hd',rfl⟩ := List.mem_map.mp hDC
      rw [Finset.disjoint_left] at hd ⊢
      intro x hx hx'
      exact hd (((hs B hB).2.1 x).mpr ⟨b,hb,hx⟩)
        (((hs D hD).2.1 x).mpr ⟨d,hd',hx'⟩)
    · intro x
      constructor
      · intro hx
        obtain ⟨D,hD,he⟩ := ((Q j C).cover x).mp hx
        obtain ⟨z,hz,hxz⟩ := ((hs D hD).2.1 x).mp he
        exact ⟨z,List.mem_flatMap.mpr ⟨D,hD,hz⟩,hxz⟩
      · rintro ⟨z,hz,hxz⟩
        obtain ⟨D,hD,he⟩ := List.mem_flatMap.mp hz
        exact ((Q j C).cover x).mpr ⟨D,hD,((hs D hD).2.1 x).mpr ⟨z,he,hxz⟩⟩
    · intro z hz
      obtain ⟨D,hD,he⟩ := List.mem_flatMap.mp hz
      exact (hs D hD).2.2 z he

theorem taggedFrontier_origin {A : Finset Ω} (P : ℕ → CellPartition A)
    (Q : ℕ → (C : Finset Ω) → CellPartition C) (href : ∀ j, P (j+1) = (P j).refine (Q j))
    (stop : ℕ → Finset Ω → Prop) [∀ j C, Decidable (stop j C)] :
    ∀ n j C, C ∈ (P j).cells → ∀ z ∈ taggedFrontier Q stop n j C,
      z.1 ≤ j+n ∧ z.2 ∈ (P z.1).cells ∧
      (z.1 = j+n ∨ stop z.1 z.2) ∧
      (z = (j,C) ∨ ∃ k B, z.1 = k+1 ∧ B ∈ (P k).cells ∧ ¬ stop k B ∧ z.2 ∈ (Q k B).cells) := by
  intro n
  induction n with
  | zero =>
    intro j C hC z hz
    have e : z = (j,C) := by simpa [taggedFrontier] using hz
    subst z
    simp [hC]
  | succ n ih =>
    intro j C hC z hz
    by_cases h : stop j C
    · have e : z = (j,C) := by simpa [taggedFrontier,h] using hz
      subst z
      simp [hC,h]
    · simp only [taggedFrontier,h,if_false] at hz
      obtain ⟨D,hD,hz⟩ := List.mem_flatMap.mp hz
      have hD' : D ∈ (P (j+1)).cells := by
        rw [href]
        exact List.mem_flatMap.mpr ⟨C,hC,hD⟩
      obtain ⟨hl,hm,he,ho⟩ := ih (j+1) D hD' z hz
      have hn : j+1+n = j+(n+1) := by omega
      rw [hn] at hl he
      refine ⟨hl,hm,he,Or.inr ?_⟩
      rcases ho with rfl | ho
      · exact ⟨j,C,rfl,hC,h,hD⟩
      · exact ho

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.taggedFrontier_partition
#print axioms AbsolutePAC.Partial.taggedFrontier_origin
