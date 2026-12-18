import AbsolutePaper.ChainLevels
import AbsolutePaper.ChainWholeEnergy
import AbsolutePaper.ChainWholeTerminal
import AbsolutePaper.ChainWholeInformation
import AbsolutePaper.ChainAssemble
import AbsolutePaper.Threshold

namespace AbsolutePAC.Partial
open scoped BigOperators

noncomputable def chainConstant : ℝ :=
  8 * Real.sqrt (1 / Real.log (4/3)) *
    ∑' j : ℕ, ((j:ℝ)+3)^2 * (Real.sqrt (1/2))^j

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem partial_rademacher_logFree
    (H : Set (I → Option Bool)) (d : ℕ)
    (hcut : ∀ idx : Fin (d+1) → I, ¬ Shatters H idx)
    (u : (I→Bool) → I → Option Bool) (hu : ∀ σ,u σ ∈ H) :
    (∑ σ : I→Bool, ∑ i, score (σ i) (u σ i)) / Fintype.card (I→Bool) ≤
      chainConstant * Real.sqrt ((Fintype.card I : ℝ)*d) := by
  classical
  let O := (I→Bool)
  letI : Nonempty O := ⟨fun _ => false⟩
  let q : ℝ := 1/Fintype.card O
  let p : O → ℝ := fun _ => q
  let A : Finset O := Finset.univ
  have hN : 0 < (Fintype.card O : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp (x : O) : 0 < p x := one_div_pos.mpr hN
  have hn : ∑ x ∈ A,p x = 1 := by
    simp only [A,p,q,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    field_simp
  have hA : A.Nonempty := Finset.univ_nonempty
  obtain ⟨P,child,h0,href,hmin,hent⟩ := iterated_refinement_partitions p u hp A hA d
    (fun idx h => hcut idx (shatters_mono (by
      intro g hg
      obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.mp hg
      exact hu σ) h))
  have hmin' (j : ℕ) (C : Finset O) (hC : C ∈ (P j).cells) :
      (∑ i, omegaMinority p u C i) ≤ (Fintype.card I : ℝ)*(1/2:ℝ)^j := by
    cases j
    · simp only [pow_zero,mul_one]
      have hi (i : I) : omegaMinority p u C i ≤ 1 := by
        unfold omegaMinority
        apply (min_le_left _ _).trans
        apply (div_le_one (Finset.sum_pos (fun x _ => hp x) ((P 0).nonempty C hC))).mpr
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun x _ _ => (hp x).le)
      simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hi i)
    · exact hmin _ C hC
  let T := ∑ σ : O, p σ * ∑ i, score (σ i) (u σ i)
  let corr (j : ℕ) := ∑ σ : O, p σ * ∑ i, realSign (σ i)*(approximants P p u j σ i).value
  let en (j : ℕ) := ∑ σ : O, p σ*∑ i, stepEnergy P p u j σ i
  let Ht (j : ℕ) := entropyWeights ((P (j+1)).cells.map (probabilityOf p A))
  let K : ℝ := 1/Real.log (4/3)
  have hK : 0 ≤ K := one_div_nonneg.mpr (Real.log_nonneg (by norm_num))
  have hm : 0 ≤ (Fintype.card I : ℝ) := Nat.cast_nonneg _
  have hd : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have hc0 : corr 0 = 0 := by
    unfold corr
    simp only [approximants,runChain,ChainState.value,p]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hz : (∑ σ : I→Bool, realSign (σ i)) = 0 :=
      Threshold.sum_sign_coordinate i
    rw [hz] <;> ring
  have he (j : ℕ) : 0 ≤ en j ∧ en j ≤ 32*(Fintype.card I : ℝ)*(1/2:ℝ)^j := by
    constructor
    · exact Finset.sum_nonneg fun σ _ => mul_nonneg (hp σ).le
        (Finset.sum_nonneg fun i _ => sq_nonneg _)
    · have hh := whole_layer_energy hA P h0 child href p hp hn u j (hmin' j)
      change en j ≤ 32*((Fintype.card I : ℝ)*(1/2:ℝ)^j) at hh
      simpa [mul_assoc] using hh
  have hh (j : ℕ) : 0 ≤ Ht j ∧ Ht j ≤ K*(d:ℝ)*((j:ℝ)+3)^3 := by
    constructor
    · unfold Ht entropyWeights
      simp only [List.map_map]
      apply List.sum_nonneg
      intro x hx
      obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hx
      have hsub := (P (j+1)).subset hC
      have he : probabilityOf p A C ≤ 1 := by
        rw [probabilityOf,hn,div_one,← hn]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => (hp x).le)
      have hn' : 0 ≤ probabilityOf p A C := div_nonneg
        (Finset.sum_nonneg fun x _ => (hp x).le) (by rw [hn]; norm_num)
      exact Real.negMulLog_nonneg hn' he
    · have hh := hent (j+1)
      have hnum : ((j+1:ℕ):ℝ)+2 = (j:ℝ)+3 := by push_cast; ring
      rw [hnum] at hh
      unfold Ht K
      convert hh using 1
      ring
  let Δ (j : ℕ) (σ : O) (i : I) :=
    (approximants P p u (j+1) σ i).value - (approximants P p u j σ i).value
  have hinc (j : ℕ) : corr (j+1)-corr j ≤ Real.sqrt (2*Ht j*en j) := by
    let rep (C : Finset O) : O := if h : C.Nonempty then Classical.choose h else fun _ => false
    have hrep (C : Finset O) (hC : C ∈ (P (j+1)).cells) : rep C ∈ C := by
      unfold rep
      rw [dif_pos ((P (j+1)).nonempty C hC)]
      exact Classical.choose_spec ((P (j+1)).nonempty C hC)
    have hconst (C : Finset O) (hC : C ∈ (P (j+1)).cells) (x : O) (hx : x ∈ C) :
        Δ j x = Δ j (rep C) := by
      have hhC := hC
      rw [href] at hhC
      obtain ⟨B,hB,_,hsub⟩ := (P j).refine_cell_subset (child j) hhC
      funext i
      unfold Δ
      rw [approximants_cell_constant P child href p u (j+1) C hC x hx (rep C) (hrep C hC),
        approximants_cell_constant P child href p u j B hB x (hsub hx) (rep C) (hsub (hrep C hC))]
    have hi := information_whole_partition (P (j+1)) (Δ j) (fun C => Δ j (rep C)) hconst
    have hc : corr (j+1)-corr j = ∑ σ : O,p σ*(∑ i,realSign (σ i)*Δ j σ i) := by
      unfold corr Δ
      simp_rw [mul_sub,Finset.sum_sub_distrib,mul_sub,Finset.sum_sub_distrib]
    rw [hc]
    exact hi
  have hterm (j : ℕ) : T ≤ corr j + 2*(Fintype.card I : ℝ)*(1/2:ℝ)^j := by
    have ht := whole_terminal_error hA P h0 child href p hp hn u (fun σ i => σ i) j (hmin' j)
    simp_rw [Finset.sum_sub_distrib,mul_sub] at ht
    rw [Finset.sum_sub_distrib] at ht
    change T-corr j ≤ 2*((Fintype.card I : ℝ)*(1/2:ℝ)^j) at ht
    linarith
  have hfinal := chained_rademacher_of_certificates T _ _ K hm hd hK corr en Ht hc0 he hh hinc hterm
  unfold T p q at hfinal
  simp_rw [← Finset.mul_sum] at hfinal
  rw [one_div_mul_eq_div] at hfinal
  refine hfinal.trans_eq ?_
  unfold chainConstant
  rw [show K*(Fintype.card I : ℝ)*d = K*((Fintype.card I : ℝ)*d) by ring,Real.sqrt_mul hK]
  ring

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.partial_rademacher_logFree
