import Discrete
import Mathlib.Combinatorics.SetFamily.Shatter

open scoped BigOperators
namespace CriticalEntropy

def realizes {ι : Type*} (x : ι → ℕ) (t : Option (ι × ℕ)) (b : Bool) : Prop :=
  match t with
  | none => b = true
  | some (i,k) => if b then k < x i else x i < k

noncomputable def patterns {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (W : Set (ι → ℕ)) (seq : κ → Option (ι × ℕ)) : Finset (Finset κ) := by
  classical
  exact Finset.univ.filter (fun P => ∃ x ∈ W, ∀ j, realizes x (seq j) (decide (j ∈ P)))

theorem realizes_exclusive {ι : Type*} (x : ι → ℕ) (t : Option (ι × ℕ)) :
    ¬(realizes x t true ∧ realizes x t false) := by
  cases t with
  | none => simp [realizes]
  | some a => exact fun h => (lt_asymm h.1 h.2)

theorem realized_patterns_sauer {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (W : Set (ι → ℕ)) (seq : κ → Option (ι × ℕ)) (d : ℕ)
    (hd : ∀ T : Finset (ι × ℕ), StrictShatters W T → T.card ≤ d) :
    (patterns W seq).card ≤ ∑ k ∈ Finset.Iic d, (Fintype.card κ).choose k := by
  classical
  let F := patterns W seq
  have unpack {P : Finset κ} (h : P ∈ F) :
      ∃ x ∈ W, ∀ j, realizes x (seq j) (decide (j ∈ P)) := (Finset.mem_filter.mp h).2
  have trace {S T : Finset κ} (hs : F.Shatters S) (ht : T ⊆ S) :
      ∃ x ∈ W, ∀ j ∈ S, realizes x (seq j) (decide (j ∈ T)) := by
    obtain ⟨P,hP,hI⟩ := hs ht
    obtain ⟨x,hx,hx'⟩ := unpack hP
    refine ⟨x,hx,fun j hj => ?_⟩
    have he : j ∈ T ↔ j ∈ P := by rw [← hI]; simp [hj]
    simpa only [he] using hx' j
  have hcard (S : Finset κ) (hS : F.Shatters S) : S.card ≤ d := by
    have hReal (j : κ) (hj : j ∈ S) : (seq j).isSome := by
      obtain ⟨x,_,hx⟩ := trace hS (Finset.empty_subset S)
      have hh := hx j hj
      cases h : seq j <;> simp [h,realizes] at hh ⊢
    have hInj : Set.InjOn seq (S : Set κ) := by
      intro j hj l hl he
      by_contra hne
      obtain ⟨x,_,hx⟩ := trace hS (Finset.singleton_subset_iff.mpr hj)
      have h₁ := hx j hj
      have h₂ := hx l hl
      simp [Ne.symm hne] at h₁ h₂
      exact realizes_exclusive x (seq l) ⟨he ▸ h₁,h₂⟩
    let real (j : S) : ι × ℕ := (seq j).get (hReal j j.2)
    have hre (j : S) : some (real j) = seq j := Option.some_get _
    have hir : Function.Injective real := by
      intro a b hab
      apply Subtype.ext
      apply hInj a.2 b.2
      rw [← hre a, ← hre b, hab]
    let T := S.attach.image real
    have hT : StrictShatters W T := by
      intro signs
      let P : Finset κ := (S.attach.filter (fun j => signs (real j)=true)).image Subtype.val
      have hPS : P ⊆ S := by
        intro j hj
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
        exact i.2
      obtain ⟨x,hx,ha⟩ := trace hS hPS
      refine ⟨x,hx,fun t ht => ?_⟩
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
      have hsign : decide ((j:κ) ∈ P) = signs (real j) := by
        have iff : (j:κ) ∈ P ↔ signs (real j)=true := by
          constructor
          · intro hm
            obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hm
            have hEq : a=j := Subtype.ext he
            subst a
            exact (Finset.mem_filter.mp ha).2
          · intro hb
            exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hb⟩,rfl⟩
        cases h : signs (real j) <;> simp [iff,h]
      have hh := ha j j.2
      rw [hsign,← hre j] at hh
      exact hh
    have hEq : T.card = S.card := by
      unfold T
      rw [Finset.card_image_of_injective _ hir,Finset.card_attach]
    exact hEq ▸ hd _ hT
  have hvc : F.vcDim ≤ d := by
    unfold Finset.vcDim
    exact Finset.sup_le fun S hS => hcard S (Finset.mem_shatterer.mp hS)
  calc
    _ ≤ F.shatterer.card := Finset.card_le_card_shatterer _
    _ ≤ ∑ k ∈ Finset.Iic F.vcDim, (Fintype.card κ).choose k :=
      Finset.card_shatterer_le_sum_vcDim
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hvc)

#print axioms realized_patterns_sauer
end CriticalEntropy
