import AbsolutePaper.Partition
import AbsolutePaper.LeafEntropy

namespace AbsolutePAC.Partial

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem PartitionCert.leaves {p : (I → Option Bool) → ℝ} (hp : ∀ g, 0 < p g)
    {d : ℕ} {η : ℝ} {S : Finset (I → Option Bool)} {T : EntropyTree}
    (h : PartitionCert p d η S T) (hvalid : T.Valid η) (hS : S.Nonempty) (hη : 0 < η) :
    ∃ cells : List (Finset (I → Option Bool)),
      cells.Pairwise Disjoint ∧
      (∀ g, g ∈ S ↔ ∃ A ∈ cells, g ∈ A) ∧
      (∀ A ∈ cells, A.Nonempty ∧ (∑ i, minority p A i) ≤ (Fintype.card I : ℝ)*η) ∧
      T.leafWeights = cells.map (fun A => mass p A / mass p S) := by
  classical
  induction h with
  | leaf S hgood =>
    refine ⟨[S], by simp, by simp, ?_, ?_⟩
    · intro A hA
      simpa [List.mem_singleton.mp hA] using And.intro hS hgood
    · simp [EntropyTree.leafWeights,div_self (mass_pos p hp S hS).ne']
  | split S i b L R hL hR ihL ihR =>
    let left := slice S i b
    let right := S \ left
    have hvol := mass_pos p hp S hS
    have hsplit := hvalid.2
    have hlpos : 0 < mass p left := by
      have hh : 0 < mass p left / mass p S := lt_of_lt_of_le (by linarith) hsplit.1
      simpa using (lt_div_iff₀ hvol).mp hh
    have hrsub : mass p left < mass p S := (div_lt_one hvol).mp hsplit.2.1
    have hvolR : mass p right = mass p S-mass p left :=
      Finset.sum_sdiff_eq_sub (slice_subset S i b)
    have hrpos : 0 < mass p right := by rw [hvolR]; linarith
    have positive_nonempty (A : Finset (I → Option Bool)) (hA : 0 < mass p A) :
        A.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne,mass] at hA
    obtain ⟨As,hAs,hAcover,hAgood,hAw⟩ := ihL hsplit.2.2.2.2.1 (positive_nonempty left hlpos)
    obtain ⟨Bs,hBs,hBcover,hBgood,hBw⟩ := ihR hsplit.2.2.2.2.2 (positive_nonempty right hrpos)
    refine ⟨As++Bs, ?_, ?_, ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hAs,hBs,?_⟩
      intro A ha B hb
      rw [Finset.disjoint_left]
      intro g hg hg'
      have hgl : g ∈ left := (hAcover g).mpr ⟨A,ha,hg⟩
      have hgr : g ∈ right := (hBcover g).mpr ⟨B,hb,hg'⟩
      exact (Finset.mem_sdiff.mp hgr).2 hgl
    · intro g
      simp only [List.mem_append,exists_prop]
      constructor
      · intro hg
        by_cases hl : g ∈ left
        · obtain ⟨A,hA,hgA⟩ := (hAcover g).mp hl
          exact ⟨A,Or.inl hA,hgA⟩
        · obtain ⟨A,hA,hgA⟩ := (hBcover g).mp (Finset.mem_sdiff.mpr ⟨hg,hl⟩)
          exact ⟨A,Or.inr hA,hgA⟩
      · rintro ⟨A,hA,hgA⟩
        rcases hA with hh | hh
        · exact slice_subset _ _ _ ((hAcover g).mpr ⟨A,hh,hgA⟩)
        · exact (Finset.mem_sdiff.mp ((hBcover g).mpr ⟨A,hh,hgA⟩)).1
    · intro A hA
      rcases List.mem_append.mp hA with hA | hA
      · exact hAgood A hA
      · exact hBgood A hA
    · simp only [EntropyTree.leafWeights,hAw,hBw,List.map_append,List.map_map]
      congr 1
      · apply List.map_congr_left
        intro A _
        simp only [Function.comp_apply]
        change mass p left / mass p S * (mass p A / mass p left) = _
        field_simp [hlpos.ne',hvol.ne']
        <;> ring
      · apply List.map_congr_left
        intro A _
        simp only [Function.comp_apply]
        change (1-mass p left / mass p S) * (mass p A / mass p right) = _
        field_simp [hrpos.ne',hvol.ne']
        rw [hvolR]
        ring

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.PartitionCert.leaves

namespace AbsolutePAC.Partial

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem partition_small_entropy
    (p : (I → Option Bool) → ℝ) (hp : ∀ g, 0 < p g) (d : ℕ)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/2)
    (S : Finset (I → Option Bool)) (hS : S.Nonempty)
    (hcut : ∀ x : Fin (d+1) → I, ¬ Shatters (S : Set (I → Option Bool)) x) :
    ∃ cells : List (Finset (I → Option Bool)),
      cells.Pairwise Disjoint ∧
      (∀ g, g ∈ S ↔ ∃ A ∈ cells, g ∈ A) ∧
      (∀ A ∈ cells, A.Nonempty ∧ (∑ i, minority p A i) ≤ (Fintype.card I : ℝ)*η) ∧
      (cells.map (fun A => Real.negMulLog (mass p A / mass p S))).sum ≤
        ((1-Real.log (η/2))/Real.log (4/3)) * (d:ℝ) * Real.log (4/η) := by
  obtain ⟨T, hc, hv⟩ := certified_partition_exists p hp d hη S hS hcut
  obtain ⟨cells, hd, hcover, hgood, hweights⟩ := hc.leaves hp hv hS hη
  refine ⟨cells,hd,hcover,hgood,?_⟩
  have hE := EntropyTree.entropy_bound hη (by linarith) T hv
  rw [hc.root_potential, EntropyTree.entropy_eq_leaf_entropy, hweights, List.map_map] at hE
  refine hE.trans ?_
  have hden : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  have hnum : 0 ≤ 1-Real.log (η/2) := by
    have hh := Real.log_nonpos (show 0 ≤ η/2 by linarith) (show η/2 ≤ 1 by linarith)
    linarith
  have hpot : 0 < potential (S : Set (I → Option Bool)) d (2/η) :=
    lt_of_lt_of_le (by norm_num) (one_le_potential _ (by simpa using hS) d _
      (by positivity))
  have hp' := Real.log_le_log hpot (potential_upper (S : Set (I → Option Bool)) d hη hη')
  rw [Real.log_pow] at hp'
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hp' (div_nonneg hnum hden.le)

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.partition_small_entropy

namespace AbsolutePAC.Partial

open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem partition_small_entropy_on_support
    (p : (I → Option Bool) → ℝ) (d : ℕ)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/2)
    (S : Finset (I → Option Bool)) (hS : S.Nonempty) (hp : ∀ g ∈ S, 0 < p g)
    (hcut : ∀ x : Fin (d+1) → I, ¬ Shatters (S : Set (I → Option Bool)) x) :
    ∃ cells : List (Finset (I → Option Bool)),
      cells.Pairwise Disjoint ∧
      (∀ g, g ∈ S ↔ ∃ A ∈ cells, g ∈ A) ∧
      (∀ A ∈ cells, A.Nonempty ∧ (∑ i, minority p A i) ≤ (Fintype.card I : ℝ)*η) ∧
      (cells.map (fun A => Real.negMulLog (mass p A / mass p S))).sum ≤
        ((1-Real.log (η/2))/Real.log (4/3)) * (d:ℝ) * Real.log (4/η) := by
  classical
  let p' (g : I → Option Bool) := if g ∈ S then p g else 1
  have hp' (g : I → Option Bool) : 0 < p' g := by
    by_cases hg : g ∈ S
    · simpa [p',hg] using hp g hg
    · simp [p',hg]
  obtain ⟨cells,hdis,hcov,hgood,hent⟩ :=
    partition_small_entropy p' hp' d hη hη' S hS hcut
  have hm {A : Finset (I → Option Bool)} (hA : A ⊆ S) : mass p' A = mass p A :=
    Finset.sum_congr rfl (fun g hg => by simp [p',hA hg])
  have hsub {A : Finset (I → Option Bool)} (hA : A ∈ cells) : A ⊆ S :=
    fun g hg => (hcov g).mpr ⟨A,hA,hg⟩
  refine ⟨cells,hdis,hcov,?_,?_⟩
  · intro A hA
    have hh := hgood A hA
    have hs (i : I) (b : Bool) : mass p' (slice A i b) = mass p (slice A i b) :=
      hm ((slice_subset A i b).trans (hsub hA))
    simpa [minority,hm (hsub hA),hs] using hh
  · have he :
        cells.map (fun A => Real.negMulLog (mass p' A / mass p' S)) =
          cells.map (fun A => Real.negMulLog (mass p A / mass p S)) := by
      apply List.map_congr_left
      intro A hA
      rw [hm (hsub hA),hm (Finset.Subset.refl S)]
    rwa [he] at hent

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.partition_small_entropy_on_support
