import AbsolutePaper.PrefixGeometry
import AbsolutePaper.SeedReindex
import AbsolutePaper.RiskLearnerCore
import Mathlib.Logic.Equiv.Fin.Basic

namespace AbsolutePAC.Risk
open scoped BigOperators

variable {F X : Type*} [Nonempty F] [MeasurableSpace X] {N : ℕ}

abbrev MarkBank (N : ℕ) := (t : Fin N) → Finset (Fin N) → Seed (t.val+1)

abbrev BankSample (N : ℕ) (X : Type*) :=
  ((Equiv.Perm (Fin N)) × MarkBank N) × (Fin N→X×ℝ)

noncomputable def sortedTraining (π : Equiv.Perm (Fin N)) (W : Fin N → X×ℝ)
    (t : Fin N) : Fin t.val → X×ℝ :=
  fun j => W (sortedPrefix π t.isLt.le j).val

noncomputable def bankPrediction (f : F → X → ℝ) (R : ℝ)
    (π : Equiv.Perm (Fin N)) (B : MarkBank N) (W : Fin N → X×ℝ)
    (t : Fin N) (x : X) : ℝ :=
  prefixSeedPrediction f R (B t (prefixSet π t.val)) (sortedTraining π W t) x

noncomputable def bankLossDifference (f : F → X → ℝ) (R : ℝ) (g : F)
    (π : Equiv.Perm (Fin N)) (B : MarkBank N) (W : Fin N→X×ℝ) (t : Fin N) : ℝ :=
  |bankPrediction f R π B W t (W (π t)).1 - (W (π t)).2| -
  |f g (W (π t)).1 - (W (π t)).2|

theorem sortedTraining_eq_of_same_prefix (π τ : Equiv.Perm (Fin N)) (W : Fin N→X×ℝ)
    (t : Fin N) (h : prefixSet π t.val = prefixSet τ t.val) :
    sortedTraining π W t = sortedTraining τ W t := by
  have aux (s s' : Finset (Fin N)) (hs : s.card = t.val) (hs' : s'.card = t.val)
      (heq : s = s') (i : Fin t.val) : (s.orderIsoOfFin hs i).val = (s'.orderIsoOfFin hs' i).val := by
    subst s'
    rfl
  funext j
  exact congrArg W (aux _ _ (prefixSet_card π t.isLt.le) (prefixSet_card τ t.isLt.le) h j)

theorem bankLossDifference_eq_of_same_exposure (f : F → X → ℝ) (R : ℝ) (g : F)
    (π τ : Equiv.Perm (Fin N)) (B B' : MarkBank N) (W : Fin N→X×ℝ)
    (t : Fin N) (h : prefixSet π (t.val+1) = prefixSet τ (t.val+1))
    (hq : π t = τ t) (hB : B t = B' t) :
    bankLossDifference f R g π B W t = bankLossDifference f R g τ B' W t := by
  have hp : prefixSet π t.val = prefixSet τ t.val := by rw [← prefixSet_erase, ← prefixSet_erase,h,hq]
  simp only [bankLossDifference,bankPrediction,hq,hB,hp,sortedTraining_eq_of_same_prefix π τ W t hp]

def extendPrefixPerm {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  finSuccEquivLast.trans ((Equiv.optionCongr e).trans finSuccEquivLast.symm)

@[simp] theorem extendPrefixPerm_last {n : ℕ} (e : Equiv.Perm (Fin n)) :
    extendPrefixPerm e (Fin.last n) = Fin.last n := by simp [extendPrefixPerm]

@[simp] theorem extendPrefixPerm_castSucc {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPrefixPerm e (Fin.castSucc i) = Fin.castSucc (e i) := by
  simp [extendPrefixPerm]

theorem appendQuery_reindex {n : ℕ} (z : Fin n → X×ℝ) (x : X)
    (e : Equiv.Perm (Fin n)) :
    appendQuery (z ∘ e) x = appendQuery z x ∘ extendPrefixPerm e := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [appendQuery]
  · simp [appendQuery]

theorem prefixSeedPrediction_reindex {n : ℕ} (f : F → X → ℝ) (R : ℝ)
    (z : Fin n → X×ℝ) (x : X) (e : Equiv.Perm (Fin n)) (u : Seed (n+1)) :
    prefixSeedPrediction f R u (z ∘ e) x =
      prefixSeedPrediction f R (pushSeed (extendPrefixPerm e) u) z x := by
  unfold prefixSeedPrediction
  rw [appendQuery_reindex]
  exact (seededPrediction_reindex R
    (fun θ j => f θ ((appendQuery z x j).1)) (fun j => (appendQuery z x j).2)
    (extendPrefixPerm e) (Fin.last n) u).trans
      (by rw [extendPrefixPerm_last])

/-- Coordinate order in which the observations before t arrived. -/
noncomputable def arrivalPrefixOrder (π : Equiv.Perm (Fin N)) (t : Fin N) :
    Fin t.val ≃ {i // i ∈ prefixSet π t.val} := by
  refine Equiv.ofBijective (fun j => ⟨π (Fin.castLE t.isLt.le j),?_⟩) ⟨?_,?_⟩
  · rw [mem_prefixSet,π.symm_apply_apply]
    exact j.isLt
  · intro i j h
    exact Fin.ext (congrArg (fun x : Fin N => x.val) (π.injective (congrArg Subtype.val h)))
  · intro i
    have hi := (mem_prefixSet π t.val i.val).mp i.property
    refine ⟨⟨(π.symm i.val).val,hi⟩,Subtype.ext ?_⟩
    exact (congrArg π (Fin.ext rfl)).trans (π.apply_symm_apply _)

noncomputable def sortedInArrival (π : Equiv.Perm (Fin N)) (t : Fin N) :
    Equiv.Perm (Fin t.val) :=
  (sortedPrefix π t.isLt.le).trans (arrivalPrefixOrder π t).symm

theorem sortedTraining_as_arrival (π : Equiv.Perm (Fin N)) (W : Fin N→X×ℝ) (t : Fin N) :
    sortedTraining π W t =
      (fun j : Fin t.val => W (π (Fin.castLE t.isLt.le j))) ∘ sortedInArrival π t := by
  funext j
  have he := (arrivalPrefixOrder π t).apply_symm_apply (sortedPrefix π t.isLt.le j)
  exact congrArg (fun i => W i.val) he.symm

theorem bankPrediction_as_arrival (f : F → X → ℝ) (R : ℝ)
    (π : Equiv.Perm (Fin N)) (B : MarkBank N) (W : Fin N→X×ℝ)
    (t : Fin N) (x : X) :
    bankPrediction f R π B W t x =
      prefixSeedPrediction f R
        (pushSeed (extendPrefixPerm (sortedInArrival π t)) (B t (prefixSet π t.val)))
        (fun j => W (π (Fin.castLE t.isLt.le j))) x := by
  rw [bankPrediction,sortedTraining_as_arrival,prefixSeedPrediction_reindex]

end AbsolutePAC.Risk

#print axioms AbsolutePAC.Risk.bankLossDifference_eq_of_same_exposure
