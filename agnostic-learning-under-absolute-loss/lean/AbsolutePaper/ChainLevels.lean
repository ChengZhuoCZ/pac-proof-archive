import AbsolutePaper.ChainPartition
import AbsolutePaper.ChainNested
import AbsolutePaper.ChainBudget

namespace AbsolutePAC.Partial

open scoped BigOperators

variable {Ω I : Type*} [DecidableEq Ω] [DecidableEq I] [Fintype I] [Nonempty I]

theorem fresh_refinement_partition (p : Ω → ℝ) (u : Ω → I → Option Bool)
    (hp : ∀ x, 0 < p x)
    (A : Finset Ω) (d : ℕ) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/2)
    (hcut : ∀ xs : Fin (d+1) → I, ¬ Shatters (A.image u : Set (I → Option Bool)) xs)
    (P : CellPartition A) :
    ∃ child : ∀ C : Finset Ω, CellPartition C,
      (∀ D ∈ (P.refine child).cells, (∑ i, omegaMinority p u D i) ≤ Fintype.card I * η) ∧
      (∀ C ∈ P.cells, entropyWeights ((child C).cells.map (probabilityOf p C)) ≤
        ((1-Real.log (η/2))/Real.log (4/3)) * (d:ℝ) * Real.log (4/η)) := by
  classical
  have hex (C : Finset Ω) : ∃ Q : CellPartition C, C ∈ P.cells →
      (∀ D ∈ Q.cells, (∑ i, omegaMinority p u D i) ≤ Fintype.card I * η) ∧
      entropyWeights (Q.cells.map (probabilityOf p C)) ≤
        ((1-Real.log (η/2))/Real.log (4/3)) * (d:ℝ) * Real.log (4/η) := by
    by_cases hC : C ∈ P.cells
    · have hc : ∀ xs : Fin (d+1) → I, ¬ Shatters (C.image u : Set (I → Option Bool)) xs := by
        intro xs hxs
        exact hcut xs (shatters_mono (fun c hc => Finset.image_subset_image (P.subset hC) hc) hxs)
      obtain ⟨cells,hd,hcov,hg,he⟩ := pullback_partition_small_entropy p u C
        (P.nonempty C hC) (fun x _ => hp x) d hη hη' hc
      exact ⟨⟨cells,hd,hcov,fun D hD => (hg D hD).1⟩,
        fun _ => ⟨fun D hD => (hg D hD).2,by simpa [entropyWeights,probabilityOf,List.map_map] using he⟩⟩
    · by_cases hc : C.Nonempty
      · exact ⟨CellPartition.initial C hc, fun hx => False.elim (hC hx)⟩
      · have he : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hc
        subst C
        exact ⟨⟨[],by simp,by simp,by simp⟩,fun hx => False.elim (hC hx)⟩
  choose child hchild using hex
  refine ⟨child,?_, fun C hC => (hchild C hC).2⟩
  intro D hD
  obtain ⟨C,hC,hD'⟩ := List.mem_flatMap.mp hD
  exact (hchild C hC).1 D hD'

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.fresh_refinement_partition

namespace AbsolutePAC.Partial
open scoped BigOperators

variable {Ω I : Type*} [DecidableEq Ω] [DecidableEq I] [Fintype I] [Nonempty I]

theorem iterated_refinement_partitions (p : Ω → ℝ) (u : Ω → I → Option Bool)
    (hp : ∀ x, 0 < p x) (A : Finset Ω) (hA : A.Nonempty) (d : ℕ)
    (hcut : ∀ xs : Fin (d+1) → I, ¬ Shatters (A.image u : Set (I → Option Bool)) xs) :
    ∃ P : ℕ → CellPartition A, ∃ child : ℕ → ∀ C : Finset Ω, CellPartition C,
      P 0 = CellPartition.initial A hA ∧
      (∀ j, P (j+1) = (P j).refine (child j)) ∧
      (∀ j, ∀ D ∈ (P (j+1)).cells,
        (∑ i, omegaMinority p u D i) ≤ Fintype.card I * (1/2:ℝ)^(j+1)) ∧
      (∀ j, entropyWeights ((P j).cells.map (probabilityOf p A)) ≤
        (d:ℝ)*((j:ℝ)+2)^3/Real.log (4/3)) := by
  classical
  let η (j : ℕ) : ℝ := (1/2)^(j+1)
  let E (j : ℕ) : ℝ := (d:ℝ)*((j:ℝ)+3)^2/Real.log (4/3)
  have refineExists (j : ℕ) (P : CellPartition A) :
      ∃ child : ∀ C : Finset Ω, CellPartition C,
        (∀ D ∈ (P.refine child).cells, (∑ i, omegaMinority p u D i) ≤ Fintype.card I*η j) ∧
        (∀ C ∈ P.cells, entropyWeights ((child C).cells.map (probabilityOf p C)) ≤ E j) := by
    have hη : 0 < η j := pow_pos (by norm_num) _
    have hη' : η j ≤ 1/2 := by
      rw [show η j = (1/2:ℝ)^j*(1/2) by simp [η,pow_succ]]
      simpa using mul_le_mul_of_nonneg_right
        (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (n:=j))
        (by norm_num : (0:ℝ) ≤ 1/2)
    obtain ⟨child,hgood,hE⟩ := fresh_refinement_partition p u hp A d hη hη' hcut P
    refine ⟨child,hgood,fun C hC => (hE C hC).trans ?_⟩
    simpa [η,E,Nat.cast_succ,add_assoc,show (1:ℝ)+2=3 by norm_num] using dyadic_entropy_cost (j+1) d
  choose next hnext using refineExists
  let P : ℕ → CellPartition A := Nat.rec (CellPartition.initial A hA) (fun j P => P.refine (next j P))
  let child (j : ℕ) := next j (P j)
  refine ⟨P,child,rfl,fun _ => rfl,fun j => (hnext j (P j)).1,?_⟩
  have hPos : ∀ C : Finset Ω, C.Nonempty → 0 < ∑ x ∈ C, p x :=
    fun C hC => Finset.sum_pos (fun x _ => hp x) hC
  have hMass := hPos A hA
  have he := refinement_entropy_telescope (fun j => (P j).cells) (probabilityOf p A)
    (by simp [P,CellPartition.initial,probabilityOf,hMass.ne'])
    (fun j => (P j).probabilities_sum p hMass.ne')
    (fun j C hC => div_nonneg ((hPos C ((P j).nonempty C hC)).le) hMass.le)
    (E := E) ?_
  · intro j
    refine (he j).trans ?_
    have hd : 0 ≤ (d:ℝ) := Nat.cast_nonneg d
    have hh := mul_le_mul_of_nonneg_left (entropy_budget_total j) hd
    have hden : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
    apply (le_div_iff₀ hden).mpr
    unfold E
    rw [← Finset.sum_div, ← Finset.mul_sum, div_mul_cancel₀ _ hden.ne']
    exact hh
  · intro j
    refine ⟨fun C => ((child j C).cells.map (probabilityOf p C)), ?_,?_⟩
    · intro C hC
      exact ⟨(child j C).probabilities_sum p (hPos C ((P j).nonempty C hC)).ne', (hnext j (P j)).2 C hC⟩
    · exact (P j).refinement_probabilities (child j) p (fun C hC => (hPos C ((P j).nonempty C hC)).ne')

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.iterated_refinement_partitions
