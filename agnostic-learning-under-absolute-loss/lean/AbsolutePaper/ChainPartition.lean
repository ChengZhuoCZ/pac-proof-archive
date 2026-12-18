import AbsolutePaper.PartitionLeaves
import AbsolutePaper.ChainPullback

namespace AbsolutePAC.Partial

open scoped BigOperators

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

noncomputable def omegaMinority (p : Ω → ℝ) (u : Ω → I → Option Bool)
    (A : Finset Ω) (i : I) : ℝ :=
  min ((∑ x ∈ A.filter (fun x => u x i = some true), p x) / ∑ x ∈ A, p x)
      ((∑ x ∈ A.filter (fun x => u x i = some false), p x) / ∑ x ∈ A, p x)

theorem pullback_partition_small_entropy (p : Ω → ℝ) (u : Ω → I → Option Bool)
    (A : Finset Ω) (hA : A.Nonempty) (hp : ∀ x ∈ A, 0 < p x)
    (d : ℕ) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/2)
    (hc : ∀ xs : Fin (d+1) → I, ¬ Shatters (A.image u : Set (I → Option Bool)) xs) :
    ∃ cells : List (Finset Ω),
      cells.Pairwise Disjoint ∧
      (∀ x, x ∈ A ↔ ∃ C ∈ cells, x ∈ C) ∧
      (∀ C ∈ cells, C.Nonempty ∧ (∑ i, omegaMinority p u C i) ≤ Fintype.card I * η) ∧
      (cells.map (fun C => Real.negMulLog ((∑ x ∈ C, p x) / ∑ x ∈ A, p x))).sum ≤
        ((1-Real.log (η/2))/Real.log (4/3)) * (d:ℝ) * Real.log (4/η) := by
  classical
  let S := A.image u
  let q := pushWeight p A u
  obtain ⟨cells,hdis,hcov,hgood,hent⟩ :=
    partition_small_entropy_on_support q d hη hη' S (hA.image u)
      (pushWeight_pos p A u hp) hc
  have hmass (B : Finset (I → Option Bool)) :
      mass q B = ∑ x ∈ pullCell A u B, p x := pullCell_weight p A u B
  have hAll : pullCell A u S = A := by
    ext x
    simp only [pullCell,Finset.mem_filter]
    exact ⟨fun hh => hh.1,fun hx => ⟨hx,Finset.mem_image_of_mem u hx⟩⟩
  have hnum (B : Finset (I → Option Bool)) (i : I) (b : Bool) :
      mass q (slice B i b) = ∑ x ∈ (pullCell A u B).filter (fun x => u x i = some b), p x := by
    rw [hmass]
    have he := pullCell_event A u B (fun g => g i = some b)
    rw [he]
    rfl
  refine ⟨cells.map (pullCell A u), ?_, pullCells_cover A u cells hcov, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact hdis.imp (fun h => pullCell_disjoint A u h)
  · intro C hC
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hC
    have hsub : B ⊆ S := fun v hv => (hcov v).mpr ⟨B,hB,hv⟩
    obtain ⟨b,hb⟩ := (hgood B hB).1
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (hsub hb)
    refine ⟨⟨x,Finset.mem_filter.mpr ⟨hx,by simpa [he] using hb⟩⟩,?_⟩
    have heq (i : I) : minority q B i = omegaMinority p u (pullCell A u B) i := by
      rw [minority,omegaMinority,hnum,hnum,hmass]
    simpa only [heq] using (hgood B hB).2
  · simp only [List.map_map,Function.comp_apply]
    simpa only [hmass,hAll] using hent

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.pullback_partition_small_entropy
