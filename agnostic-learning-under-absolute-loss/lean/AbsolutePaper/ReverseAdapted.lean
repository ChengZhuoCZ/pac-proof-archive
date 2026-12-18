import AbsolutePaper.ReverseInfo

namespace AbsolutePAC.Risk
open MeasureTheory Set
variable {F X : Type*} [Nonempty F] [MeasurableSpace X] {N : ℕ}
  [MeasurableSpace (Fin N)] [MeasurableSingletonClass (Fin N)] [MeasurableSpace (Equiv.Perm (Fin N))]
  [MeasurableSingletonClass (Equiv.Perm (Fin N))]
  [∀ t : Fin N, MeasurableSpace (Seed (t.val+1))]
  [∀ t : Fin N, MeasurableSingletonClass (Seed (t.val+1))]

theorem adapted_bank_reverse (f : F→X→ℝ) (hm : ∀ k, Measurable (empiricalData (m:=k) f))
    {R : ℝ} (g : F) (hg : Measurable (f g)) (t : Fin N) :
    Measurable[reverseInfo (N:=N) (X:=X) (N-t.val)]
      (fun ω : BankSample N X => bankLossDifference f R g ω.1.1 ω.1.2 ω.2 t) := by
  classical
  let s := suffixPositions (N:=N) (t.val+1)
  let key (ω : BankSample N X) := ((suffixObservation s ω.1.1,ω.1.1 t),ω.1.2 t)
  let Tau (v : ({i // i∈s}→Fin N) × Fin N) : Equiv.Perm (Fin N) :=
    if h : ∃ π : Equiv.Perm (Fin N), suffixObservation s π = v.1 ∧ π t = v.2 then
      Classical.choose h else Equiv.refl _
  let D (z : ((({i // i∈s}→Fin N)×Fin N)×(Finset (Fin N)→Seed (t.val+1)))×(Fin N→X×ℝ)) :=
    bankRowLoss f R g z.2 t (Tau z.1.1) z.1.2
  have hd : Measurable D := measurable_finite_side _ (fun a =>
    measurable_bankRowLoss_W f hm g hg t (Tau a.1) a.2)
  have hcut : N-(N-t.val) = t.val := Nat.sub_sub_self t.isLt.le
  have ht : N-(N-t.val) ≤ t.val := hcut.le
  have h_t := exposureInfo_measurable_coord (X:=fun i : Fin N =>
    Fin N × (Finset (Fin N) → Seed (i.val+1))) (Prod.snd : BankSample N X → _)
    reverseData (p:=fun i : Fin N => N-(N-t.val) ≤ i.val) t ht
  have hk₁ : Measurable[reverseInfo (N:=N) (X:=X) (N-t.val)]
      (fun w : BankSample N X => suffixObservation s w.1.1) := by
    letI : MeasurableSpace (BankSample N X) := reverseInfo (N:=N) (X:=X) (N-t.val)
    apply measurable_pi_lambda
    intro j
    have hj : N-(N-t.val) ≤ j.val.val := by
      rw [hcut]
      exact (Nat.le_succ t.val).trans ((Finset.mem_filter.mp j.property).2)
    exact measurable_fst.comp (exposureInfo_measurable_coord (Prod.snd : BankSample N X → _)
      reverseData (p:=fun i : Fin N => N-(N-t.val) ≤ i.val) j.val hj)
  have hkey : Measurable[reverseInfo (N:=N) (X:=X) (N-t.val)] key :=
    (hk₁.prodMk (measurable_fst.comp h_t)).prodMk (measurable_snd.comp h_t)
  have hW : Measurable[reverseInfo (N:=N) (X:=X) (N-t.val)]
      (Prod.snd : BankSample N X → (Fin N→X×ℝ)) :=
    exposureInfo_measurable_aux _ _ _
  have hh := hd.comp (hkey.prodMk hW)
  suffices heq : ∀ ω : BankSample N X,
      bankLossDifference f R g ω.1.1 ω.1.2 ω.2 t = D (key ω,ω.2) by
    have heq' := funext heq
    rw [heq']
    exact hh
  intro ω
  let τ := Tau (key ω).1
  have hτ : suffixObservation s τ = suffixObservation s ω.1.1 ∧ τ t = ω.1.1 t := by
    have ex : ∃ π : Equiv.Perm (Fin N), suffixObservation s π = suffixObservation s ω.1.1 ∧
        π t = ω.1.1 t := ⟨ω.1.1,rfl,rfl⟩
    simpa [τ,Tau,key,ex] using Classical.choose_spec ex
  have he : s.image τ = s.image ω.1.1 := by
    exact Finset.image_congr (fun j hj => congrFun hτ.1 ⟨j,hj⟩)
  have hp : prefixSet τ (t.val+1) = prefixSet ω.1.1 (t.val+1) := by
    rw [← remaining_is_prefix τ (t.val+1),← remaining_is_prefix ω.1.1 (t.val+1)]
    change Finset.univ \ s.image τ = Finset.univ \ s.image ω.1.1
    rw [he]
  exact (bankLossDifference_eq_of_same_exposure f R g τ ω.1.1 ω.1.2 ω.1.2 ω.2 t hp hτ.2 rfl).symm

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.adapted_bank_reverse
