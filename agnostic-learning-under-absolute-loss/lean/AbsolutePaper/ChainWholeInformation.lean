import AbsolutePaper.ChainInformation
import AbsolutePaper.ChainNested
import AbsolutePaper.ChainMass

namespace AbsolutePAC.Partial

open scoped BigOperators

variable {I : Type*} [DecidableEq I] [Fintype I]

theorem CellPartition.cells_nodup {Ω : Type*} [DecidableEq Ω] {A : Finset Ω}
    (P : CellPartition A) : P.cells.Nodup := by
  change P.cells.Pairwise (fun a b => a ≠ b)
  apply List.Pairwise.imp_of_mem _ P.disjoint
  intro C D hC hD hdis he
  subst D
  obtain ⟨x,hx⟩ := P.nonempty C hC
  exact Finset.disjoint_left.mp hdis hx hx

theorem information_whole_partition
    (P : CellPartition (Finset.univ : Finset (I→Bool)))
    (D : (I→Bool) → I → ℝ) (z : Finset (I→Bool) → I → ℝ)
    (hz : ∀ C ∈ P.cells, ∀ σ ∈ C, D σ = z C) :
    let N : ℝ := Fintype.card (I→Bool)
    let p : ℝ := 1/N
    (∑ σ : I→Bool, p * (∑ i, realSign (σ i)*D σ i)) ≤
      Real.sqrt (2 * entropyWeights (P.cells.map (probabilityOf (fun _ => p) Finset.univ)) *
        (∑ σ : I→Bool, p * ∑ i, (D σ i)^2)) := by
  classical
  let N : ℝ := Fintype.card (I→Bool)
  let p : ℝ := 1/N
  let w (C : Finset (I→Bool)) := (C.card : ℝ)/N
  let S := P.cells.toFinset
  let T := { C // C ∈ S }
  let M (C : Finset (I→Bool)) := (∑ σ ∈ C, ∑ i, realSign (σ i)*z C i)/(C.card : ℝ)
  let A (C : Finset (I→Bool)) := Real.log (N/(C.card : ℝ))
  let B (C : Finset (I→Bool)) := ∑ i, (z C i)^2
  have hN : 0 < N := by
    letI : Nonempty (I→Bool) := ⟨fun _ => false⟩
    change 0 < (Fintype.card (I→Bool) : ℝ)
    exact_mod_cast Fintype.card_pos
  have hcard (C : T) : 0 < (C.val.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (P.nonempty _ (List.mem_toFinset.mp C.property))
  have hcard' (C : T) : (C.val.card : ℝ) ≤ N := by
    change (C.val.card : ℝ) ≤ Fintype.card (I→Bool)
    exact_mod_cast Finset.card_le_univ C.val
  have hw (C : T) : 0 ≤ w C := div_nonneg (hcard C).le hN.le
  have hA (C : T) : 0 ≤ A C := Real.log_nonneg ((le_div_iff₀ (hcard C)).mpr (by simpa using hcard' C))
  have hB (C : T) : 0 ≤ B C := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmgf (C : T) (l : ℝ) (hl : 0 < l) : l*M C ≤ A C+l^2*B C/2 := by
    have hfull := sign_exp_average_le (fun i => l*z C i)
    have hi (σ : I→Bool) : (∑ i, realSign (σ i)*(l*z C i)) = l*(∑ i, realSign (σ i)*z C i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have he : (∑ i, (l*z C i)^2)/2 = l^2*B C/2 := by
      simp_rw [mul_pow,←Finset.mul_sum]
      rfl
    simp_rw [hi,he] at hfull
    have hf := (div_le_iff₀ hN).mp hfull
    exact uniform_cell_log_mgf (fun σ => ∑ i, realSign (σ i)*z C i)
      C.val (P.nonempty _ (List.mem_toFinset.mp C.property)) l (l^2*B C/2)
      (by simpa [N,mul_comm] using hf)
  have hCS := weighted_entropy_cells (fun C : T => w C) (fun C : T => A C)
    (fun C : T => B C) (fun C : T => M C) hw hA hB hmgf
  have hlist (f : Finset (I→Bool) → ℝ) :
      (∑ C : T, f C) = (P.cells.map f).sum := by
    rw [Finset.sum_coe_sort]
    exact List.sum_toFinset _ P.cells_nodup
  rw [hlist (fun C => w C*M C),hlist (fun C => w C*A C),hlist (fun C => w C*B C)] at hCS
  have hprob (C : Finset (I→Bool)) : probabilityOf (fun _ => p) Finset.univ C = w C := by
    unfold probabilityOf
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    change (C.card : ℝ)*p/(N*p) = (C.card : ℝ)/N
    dsimp [p]
    field_simp
  have hM : (P.cells.map (fun C => w C * M C)).sum =
      ∑ σ : I→Bool, p*(∑ i, realSign (σ i)*D σ i) := by
    rw [← sum_cells_cover_mass _ P.cells Finset.univ P.disjoint P.cover]
    apply congrArg List.sum
    apply List.map_congr_left
    intro C hC
    have hc := hcard ⟨C,List.mem_toFinset.mpr hC⟩
    have hf : (∑ σ ∈ C, ∑ i, realSign (σ i)*D σ i) =
        ∑ σ ∈ C, ∑ i, realSign (σ i)*z C i := by
      exact Finset.sum_congr rfl (fun σ hσ => by rw [hz C hC σ hσ])
    rw [← Finset.mul_sum,hf]
    dsimp [w,M,p]
    field_simp <;> ring
  have hE : (P.cells.map (fun C => w C * B C)).sum =
      ∑ σ : I→Bool, p*∑ i,(D σ i)^2 := by
    rw [← sum_cells_cover_mass _ P.cells Finset.univ P.disjoint P.cover]
    apply congrArg List.sum
    apply List.map_congr_left
    intro C hC
    have hh : (∑ σ ∈ C,p*∑ i,(D σ i)^2) = ∑ σ ∈ C,p*∑ i,(z C i)^2 :=
      Finset.sum_congr rfl (fun σ hσ => by rw [hz C hC σ hσ])
    rw [hh,Finset.sum_const,nsmul_eq_mul]
    unfold w B p
    ring
  have hH : (P.cells.map (fun C => w C * A C)).sum =
      entropyWeights (P.cells.map (probabilityOf (fun _ => p) Finset.univ)) := by
    unfold entropyWeights
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro C hC
    rw [Function.comp_apply,hprob,Real.negMulLog]
    have hc := hcard ⟨C,List.mem_toFinset.mpr hC⟩
    unfold w A
    rw [Real.log_div hN.ne' hc.ne',Real.log_div hc.ne' hN.ne']
    ring
  rw [hM,hE,hH] at hCS
  exact hCS

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.information_whole_partition
