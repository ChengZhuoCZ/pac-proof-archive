import Reduction
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
namespace CriticalEntropy

def StrictShatters {ι : Type*} (W : Set (ι → ℕ)) (T : Finset (ι × ℕ)) : Prop :=
  ∀ b : ι × ℕ → Bool, ∃ x ∈ W, ∀ t ∈ T,
    if b t then t.2 < x t.1 else x t.1 < t.2

noncomputable def natLift {n : ℕ} (β : ℝ) (q : ℕ) (v : Fin n → ℝ)
    (p : Fin n × Fin q) : ℕ :=
  interleave β (v p.1) q p.2

theorem interleave_bounded {β v : ℝ} (hβ : 0 < β) (hv : v ≤ 1)
    {q j : ℕ} (hq : 0 < q) (hj : j < q) :
    interleave β v q j ≤ ⌈2/β⌉₊+1 := by
  let A := ⌈(2:ℝ)/β⌉₊
  let w := ⌊(v+1)/β⌋₊
  have hw : w ≤ A :=
    Nat.floor_le_of_le ((div_le_div_of_nonneg_right (by linarith : v+1 ≤ 2) hβ.le).trans (Nat.le_ceil _))
  have hA : A ≤ A*q := by
    simpa using Nat.mul_le_mul_left A hq
  have hm : (A+2)*q = A*q+2*q := Nat.add_mul _ _ _
  have hh : w+j < (A+2)*q := by omega
  have ht := (Nat.div_lt_iff_lt_mul hq).mpr hh
  exact Nat.le_of_lt_succ ht

theorem strictShatter_lift_card {n q : ℕ} (hq : 0 < q)
    {β γ : ℝ} (hβ : 0 < β) (hγ : γ ≤ (q:ℝ)*β)
    {V : Set (Fin n → ℝ)} (hV : V ⊆ Cube n)
    {T : Finset ((Fin n × Fin q) × ℕ)} (hT : StrictShatters (natLift β q '' V) T) :
    T.card ≤ fatDim V γ := by
  classical
  let origin (t : (Fin n × Fin q) × ℕ) : Fin n := t.1.1
  let threshold (t : (Fin n × Fin q) × ℕ) : ℝ :=
    interleaveThreshold β q t.1.2 t.2
  have hsep : 0 < (q:ℝ)*β := by
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    positivity
  have sepOrder (a b : (Fin n × Fin q) × ℕ) (ha : a ∈ T) (hb : b ∈ T)
      (hO : origin a = origin b) (hP : threshold b ≤ threshold a) : a = b := by
    by_contra hne
    let f (t : (Fin n × Fin q) × ℕ) : Bool := decide (t = a)
    obtain ⟨_,⟨v,hv,rfl⟩,hsh⟩ := hT f
    have hA := hsh a ha
    have hB := hsh b hb
    simp [f, Ne.symm hne] at hA hB
    have hpa := interleave_plus hβ (hV hv (origin a)).1 hq le_rfl (show
      a.2 < interleave β (v (origin a)) q a.1.2 from hA)
    have hpb := interleave_minus hβ hq le_rfl (show
      interleave β (v (origin b)) q b.1.2 < b.2 from hB)
    change (q:ℝ)*β/2 ≤ v (origin a)-threshold a at hpa
    change (q:ℝ)*β/2 ≤ threshold b-v (origin b) at hpb
    rw [hO] at hpa
    linarith
  have hInj : Set.InjOn origin (T : Set ((Fin n × Fin q) × ℕ)) := by
    intro a ha b hb hab
    obtain h | h := le_total (threshold b) (threshold a)
    · exact sepOrder _ _ ha hb hab h
    · exact (sepOrder _ _ hb ha hab.symm h).symm
  rw [← Finset.card_image_of_injOn hInj]
  apply card_le_fatDim
  let a (i : Fin n) : ℝ :=
    if h : ∃ t ∈ T, origin t = i then threshold (Classical.choose h) else 0
  have ha (t : (Fin n × Fin q) × ℕ) (ht : t ∈ T) : a (origin t) = threshold t := by
    unfold a
    split
    · rename_i h
      have hp := Classical.choose_spec h
      rw [hInj hp.1 ht hp.2]
    · expose_names
      exact (h ⟨t,ht,rfl⟩).elim
  refine ⟨a, fun signs => ?_⟩
  obtain ⟨_,⟨v,hv,rfl⟩,hsgn⟩ := hT (fun t => signs (origin t))
  refine ⟨v,hv,fun i hi => ?_⟩
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
  rw [ha t ht]
  have hm := hsgn t ht
  split
  · rename_i h
    rw [if_pos h] at hm
    exact interleave_plus hβ (hV hv (origin t)).1 hq hγ hm
  · rename_i h
    rw [if_neg h] at hm
    exact interleave_minus hβ hq hγ hm

#print axioms interleave_bounded
#print axioms strictShatter_lift_card
end CriticalEntropy
