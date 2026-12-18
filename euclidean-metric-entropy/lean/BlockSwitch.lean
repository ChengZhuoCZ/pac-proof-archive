import Definitions

namespace CriticalEntropy

private abbrev coord {d m : ℕ} : Fin d × Fin m ≃ Fin (d*m) := finProdFinEquiv

noncomputable def blockRow {d m : ℕ} (a : ℝ) (t : Fin d → Fin (m+1))
    (b : Fin (d*m) → Bool) (j : Fin (d*m)) : ℝ :=
  finRow m (t (coord.symm j).1) (coord.symm j).2 / 2 +
    (if b j then a else -a)

def blockSwitch (d m : ℕ) (a : ℝ) : Set (Fin (d*m) → ℝ) :=
  {x | ∃ t b, x = blockRow a t b}

private theorem blockRow_bounds {d m : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (t : Fin d → Fin (m+1)) (b : Fin (d*m) → Bool) (j : Fin (d*m)) :
    (if ((coord.symm j).2 : ℕ) < (t (coord.symm j).1 : ℕ)
      then 1/2-a ≤ blockRow a t b j ∧ blockRow a t b j ≤ 1/2+a
      else -1/2-a ≤ blockRow a t b j ∧ blockRow a t b j ≤ -1/2+a) := by
  unfold blockRow finRow
  split <;> split <;> constructor <;> linarith

theorem blockSwitch_cube {d m : ℕ} {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1/2) :
    blockSwitch d m a ⊆ Cube (d*m) := by
  rintro _ ⟨t,b,rfl⟩ j
  have h := blockRow_bounds ha t b j
  change -1 ≤ _ ∧ _ ≤ 1
  split at h <;> obtain ⟨h₁,h₂⟩ := h <;> constructor <;> linarith

theorem blockSwitch_fatDim {d m : ℕ} (hm : 0 < m) {a : ℝ}
    (ha : 0 ≤ a) (ha' : a < 1/2) :
    fatDim (blockSwitch d m a) 1 = d := by
  classical
  apply le_antisymm
  · unfold fatDim
    apply Finset.sup_le
    intro k hk
    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨v,hv⟩ := (Finset.mem_filter.mp hI).2
    have ordered (j : Fin (d*m)) {t u : Fin d → Fin (m+1)} {b c : Fin (d*m) → Bool}
        (h : 1 ≤ blockRow a t b j - blockRow a u c j) :
        ((coord.symm j).2 : ℕ) < (t (coord.symm j).1 : ℕ) ∧
        ¬ ((coord.symm j).2 : ℕ) < (u (coord.symm j).1 : ℕ) := by
      have ht := blockRow_bounds ha t b j
      have hu := blockRow_bounds ha u c j
      split at ht <;> split at hu <;> simp_all only [true_and, not_false_eq_true, and_self]
      all_goals obtain ⟨htl,htu⟩ := ht; obtain ⟨hul,huu⟩ := hu; linarith
    have exclude (i j : Fin (d*m)) (hi : i ∈ I) (hj : j ∈ I)
        (he : (coord.symm i).1 = (coord.symm j).1)
        (hl : (coord.symm i).2 < (coord.symm j).2) : False := by
      have hij : j ≠ i := by intro h; subst j; exact lt_irrefl _ hl
      obtain ⟨_,⟨t,b,rfl⟩,ht⟩ := hv (fun k => decide (k ≠ i))
      obtain ⟨_,⟨u,c,rfl⟩,hu⟩ := hv (fun _ => true)
      obtain ⟨_,⟨w,e,rfl⟩,hw⟩ := hv (fun _ => false)
      have ht₁ := ht i hi
      have ht₂ := ht j hj
      have hu₁ := hu i hi
      have hw₂ := hw j hj
      simp [hij] at ht₁ ht₂ hu₁ hw₂
      have h₁ := (ordered i (t := u) (u := t) (b := c) (c := b) (by linarith [ht₁,hu₁])).2
      have h₂ := (ordered j (t := t) (u := w) (b := b) (c := e) (by linarith [ht₂,hw₂])).1
      rw [← he] at h₂
      exact h₁ (lt_trans hl h₂)
    have H := Finset.card_le_card_of_injOn (s := I) (t := Finset.univ)
      (fun j : Fin (d*m) => (coord.symm j).1) (fun _ _ => Finset.mem_univ _) (by
        intro i hi j hj h
        rcases lt_trichotomy (coord.symm i).2 (coord.symm j).2 with hl|he|hg
        · exact (exclude i j hi hj h hl).elim
        · exact coord.symm.injective (Prod.ext h he)
        · exact (exclude j i hj hi h.symm hg).elim)
    simpa using H
  · let first (i : Fin d) : Fin (d*m) := coord (i, ⟨0,hm⟩)
    have hf : Function.Injective first := fun i j h => congrArg Prod.fst (coord.injective h)
    let I := Finset.univ.image first
    have hs : FatShatters (blockSwitch d m a) 1 I := by
      refine ⟨fun _ => 0, fun s => ?_⟩
      let t (i : Fin d) : Fin (m+1) := if s (first i) then ⟨m,Nat.lt_succ_self m⟩ else 0
      refine ⟨blockRow a t s, ⟨t,s,rfl⟩, ?_⟩
      intro j hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
      cases h : s (first i) <;>
        simp [blockRow, first, finRow, t, h, show s (coord (i,⟨0,hm⟩)) = s (first i) from rfl, hm] <;> linarith
    have h := card_le_fatDim hs
    simpa [I, Finset.card_image_of_injective _ hf] using h

#print axioms blockSwitch_fatDim
#print axioms blockSwitch_cube
end CriticalEntropy
