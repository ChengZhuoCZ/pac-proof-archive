import AbsolutePaper.ReverseFiberBridge
import AbsolutePaper.QueryReindex
import AbsolutePaper.RiskBounds

namespace AbsolutePAC.Risk
open MeasureTheory
open scoped BigOperators
variable {F X : Type*} [Nonempty F] [MeasurableSpace X] {N : ℕ}

noncomputable def bankRowLoss (f : F→X→ℝ) (R : ℝ) (g : F)
    (W : Fin N→X×ℝ) (t : Fin N) (π : Equiv.Perm (Fin N))
    (row : Finset (Fin N) → Seed (t.val+1)) : ℝ :=
  |prefixSeedPrediction f R (row (prefixSet π t.val))
    (sortedTraining π W t) (W (π t)).1-(W (π t)).2|
  - |f g (W (π t)).1-(W (π t)).2|

theorem bank_reverse_mean_bound (f : F→X→ℝ) {R a : ℝ} (ha : 0 < a)
    (hf : ∀ θ x, f θ x ∈ Set.Icc (-R) R) (d : ℕ)
    (hfat : ∀ xs : Fin (d+1) → X, ¬ Threshold.ListFatShatters f xs a)
    (g : F) (W : Fin N→X×ℝ) (t : Fin N) (π₀ : Equiv.Perm (Fin N))
    [MeasurableSpace (Seed (t.val+1))] [MeasurableSingletonClass (Seed (t.val+1))] :
    let s := suffixPositions (N:=N) (t.val+1)
    let Q := Measure.pi (fun _ : Finset (Fin N) => uniformFinite (Seed (t.val+1)))
    fiberAverage (suffixObservation s)
        (fun π => ∫ row, bankRowLoss f R g W t π row ∂Q) (suffixObservation s π₀) ≤
      a+max (R-a) 0*(Partial.chainConstant*Real.sqrt (((t.val+1:ℕ):ℝ)*d))/(t.val+1:ℕ) := by
  classical
  let s := suffixPositions (N:=N) (t.val+1)
  let S := remaining s π₀
  have hs : S = prefixSet π₀ (t.val+1) := remaining_is_prefix π₀ _
  let e : Fin (t.val+1) ≃ {i // i ∈ S} :=
    (sortedPrefix π₀ t.isLt).trans
      (Equiv.subtypeEquivRight fun i => by rw [hs])
  let G (i : Fin N) :=
    if hi : i ∈ S then
      (∑ u : Seed (t.val+1),
        |seededPrediction R (fun θ k => f θ (W (e k).val).1)
          (fun k => (W (e k).val).2) (e.symm ⟨i,hi⟩) u-(W i).2|) /
        Fintype.card (Seed (t.val+1)) - |f g (W i).1-(W i).2|
    else 0
  have ht : t ∉ s := by simp [s,suffixPositions]
  have hG (j : Fin (t.val+1)) :
      G (e j).val =
      (∑ u : Seed (t.val+1), |seededPrediction R (fun θ k => f θ (W (e k).val).1)
        (fun k => (W (e k).val).2) j u-(W (e j).val).2|) /
        Fintype.card (Seed (t.val+1)) - |f g (W (e j).val).1-(W (e j).val).2| := by
    simp [G,(e j).property]
  have hfiber (π : Equiv.Perm (Fin N)) (hπ : π ∈ suffixFiber s π₀) :
      (∫ row, bankRowLoss f R g W t π row
        ∂(Measure.pi fun _ : Finset (Fin N) => uniformFinite (Seed (t.val+1)))) = G (π t) := by
    have hπ' : ∀ j ∈ s, π j = π₀ j := by
      simpa only [suffixFiber,Finset.mem_filter,Finset.mem_univ,true_and] using hπ
    have he : s.image π = s.image π₀ := Finset.image_congr hπ'
    have hS : prefixSet π (t.val+1) = S := by
      rw [← remaining_is_prefix π (t.val+1)]
      change Finset.univ \ s.image π = Finset.univ \ s.image π₀
      rw [he]
    have hq : π t ∈ S := by rw [← hS,mem_prefixSet,π.symm_apply_apply]; exact Nat.lt_succ_self _
    have her : prefixSet π t.val = S.erase (π t) := by rw [← hS,prefixSet_erase]
    let q : {i // i ∈ S} := ⟨π t,hq⟩
    let train : Fin t.val ≃ {i // i ∈ S.erase q.val} :=
      (sortedPrefix π t.isLt.le).trans (Equiv.subtypeEquivRight fun i => by rw [her])
    have hi : Nonempty (Seed (t.val+1)) := ⟨(Equiv.refl _,fun _ => false)⟩
    letI := hi
    let d' (u : Seed (t.val+1)) :=
      |prefixSeedPrediction f R u (sortedTraining π W t) (W (π t)).1-(W (π t)).2| -
        |f g (W (π t)).1-(W (π t)).2|
    change (∫ row : Finset (Fin N) → Seed (t.val+1), d' (row (prefixSet π t.val))
      ∂(Measure.pi fun _ : Finset (Fin N) => uniformFinite (Seed (t.val+1)))) = _
    rw [integrate_mark_slot (prefixSet π t.val) d']
    have hh := mean_loss_appended_query q train e W f R
    simp only [d',Finset.sum_sub_distrib]
    have hcard : (Fintype.card (Seed (t.val+1)) : ℝ) ≠ 0 := (seedCard_pos _).ne'
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [sub_div]
    simp only [G,hq,dif_pos]
    have hh' :
      (∑ u : Seed (t.val+1), |prefixSeedPrediction f R u (sortedTraining π W t) (W (π t)).1 -
          (W (π t)).2|) =
        ∑ u : Seed (t.val+1), |seededPrediction R (fun θ k => f θ (W (e k).val).1)
          (fun k => (W (e k).val).2) (e.symm ⟨π t,hq⟩) u-(W (π t)).2| := by
      exact hh
    rw [hh']
    field_simp
  have hRev := reverse_width_bound s π₀ ht (t.val+1) (Nat.succ_pos _) e f
    (fun i => (W i).1) (fun i => (W i).2) ha (fun θ i => hf θ _) d hfat g G hG
  have hmean := suffix_fiber_mean_next s π₀ ht G _ hfiber
  change _ ≤ _
  rw [hmean,← uniform_next_given_suffix s π₀ ht]
  exact hRev

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.bank_reverse_mean_bound
