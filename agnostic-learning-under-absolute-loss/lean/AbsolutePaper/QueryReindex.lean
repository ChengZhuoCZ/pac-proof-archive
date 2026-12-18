import AbsolutePaper.CoupledLearner

namespace AbsolutePAC.Risk
open scoped BigOperators
variable {I F X : Type*} [DecidableEq I] [Nonempty F] [MeasurableSpace X] {n : ℕ}

noncomputable def appendIndexEquiv {S : Finset I} (q : {i // i ∈ S})
    (e : Fin n ≃ {i // i ∈ S.erase q.val}) : Fin (n+1) ≃ {i // i ∈ S} := by
  refine Equiv.ofBijective (Fin.snoc (fun j => ⟨(e j).val,(Finset.mem_erase.mp (e j).property).2⟩) q) ⟨?_,?_⟩
  · intro i j hij
    revert hij
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases (fun _ => rfl) (fun j' h => ?_) j
      have hq : (e j').val = q.val := by
        simpa only [Fin.snoc_castSucc,Fin.snoc_last] using
          (congrArg (fun v : {i // i ∈ S} => v.val) h).symm
      exact ((Finset.mem_erase.mp (e j').property).1 hq).elim
    · refine Fin.lastCases (fun h => ?_) (fun j' h => ?_) j
      · have hq : (e i').val = q.val := by
          simpa only [Fin.snoc_castSucc,Fin.snoc_last] using
            congrArg (fun v : {i // i ∈ S} => v.val) h
        exact ((Finset.mem_erase.mp (e i').property).1 hq).elim
      · have h' : (e i').val = (e j').val := by
          simpa only [Fin.snoc_castSucc] using congrArg (fun v : {i // i ∈ S} => v.val) h
        rw [e.injective (Subtype.ext h')]
  · intro i
    by_cases h : i.val = q.val
    · exact ⟨Fin.last n, by simpa using (Subtype.ext h.symm : q = i)⟩
    · let j := e.symm ⟨i.val,Finset.mem_erase.mpr ⟨h,i.property⟩⟩
      refine ⟨Fin.castSucc j,Subtype.ext ?_⟩
      simp [j]

@[simp] theorem appendIndexEquiv_last {S : Finset I} (q : {i // i ∈ S})
    (e : Fin n ≃ {i // i ∈ S.erase q.val}) :
    appendIndexEquiv q e (Fin.last n) = q := by simp [appendIndexEquiv]

@[simp] theorem appendIndexEquiv_castSucc {S : Finset I} (q : {i // i ∈ S})
    (e : Fin n ≃ {i // i ∈ S.erase q.val}) (j : Fin n) :
    (appendIndexEquiv q e (Fin.castSucc j)).val = (e j).val := by
  simp [appendIndexEquiv]

theorem mean_loss_appended_query {S : Finset I} (q : {i // i ∈ S})
    (train : Fin n ≃ {i // i ∈ S.erase q.val}) (all : Fin (n+1) ≃ {i // i ∈ S})
    (W : I → X×ℝ) (f : F → X → ℝ) (R : ℝ) :
    (∑ u : Seed (n+1), |prefixSeedPrediction f R u (fun j => W (train j).val) (W q.val).1 -
      (W q.val).2|) =
      ∑ u : Seed (n+1), |seededPrediction R (fun θ j => f θ (W (all j).val).1)
        (fun j => (W (all j).val).2) (all.symm q) u - (W q.val).2| := by
  let a := appendIndexEquiv q train
  let e := a.trans all.symm
  let z (j : Fin (n+1)) := W (a j).val
  have hz : appendQuery (fun j => W (train j).val) (W q.val).1 =
      Function.update z (Fin.last n) ((W q.val).1,0) := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [appendQuery,z,a]
    · simp [appendQuery,z,a]
  have hv : (fun θ j => f θ ((Function.update z (Fin.last n) ((W q.val).1,0) j).1)) =
      fun θ j => f θ (z j).1 := by
    funext θ j
    by_cases hj : j = Fin.last n
    · subst j
      simp [z,a]
    · simp [Function.update_of_ne hj]
  have hy : (fun j => ((Function.update z (Fin.last n) ((W q.val).1,0) j).2)) =
      Function.update (fun j => (z j).2) (Fin.last n) 0 := by
    funext j
    by_cases hj : j = Fin.last n
    · subst j
      simp
    · rw [Function.update_of_ne hj,Function.update_of_ne hj]
  have he : e (Fin.last n) = all.symm q := by simp [e,a]
  have he' (j : Fin (n+1)) : all (e j) = a j := by simp [e]
  have hcomp : (fun j => (W (all j).val).2) ∘ e = (fun j => (z j).2) := by
    funext j
    simp only [Function.comp_apply,he',z]
  simp only [prefixSeedPrediction,hz,hv,hy,seededPrediction_ignores_label]
  simpa only [hcomp,he,he',Equiv.apply_symm_apply,z] using
    seeded_mean_loss_reindex R (fun θ j => f θ (W (all j).val).1)
      (fun j => (W (all j).val).2) e (Fin.last n)

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.mean_loss_appended_query
