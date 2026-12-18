import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

namespace AbsolutePAC.Partial

open scoped BigOperators

variable {I : Type*}

def Shatters {J : Type*} (G : Set (I → Option Bool)) (x : J → I) : Prop :=
  ∀ s : J → Bool, ∃ g ∈ G, ∀ j, g (x j) = some (s j)

def child (G : Set (I → Option Bool)) (i : I) (b : Bool) : Set (I → Option Bool) :=
  {g | g ∈ G ∧ g i = some b}

def extend {J : Type*} (x : J → I) (i : I) : Option J → I
  | none => i
  | some j => x j

theorem shatters_mono {J : Type*} {G H : Set (I → Option Bool)}
    (h : G ⊆ H) {x : J → I} (hs : Shatters G x) : Shatters H x := by
  intro s
  obtain ⟨g,hg,hw⟩ := hs s
  exact ⟨g,h hg,hw⟩

theorem shatters_child {J : Type*} {G : Set (I → Option Bool)} {i : I}
    {b : Bool} {x : J → I} (hs : Shatters (child G i b) x) : Shatters G x :=
  shatters_mono (fun _ h => h.1) hs

theorem shatters_extend {J : Type*} {G : Set (I → Option Bool)} {i : I} {x : J → I}
    (h₁ : Shatters (child G i true) x) (h₀ : Shatters (child G i false) x) :
    Shatters G (extend x i) := by
  intro s
  have h : Shatters (child G i (s none)) x := by cases hs : s none <;> assumption
  obtain ⟨g,hg,hw⟩ := h (fun j => s (some j))
  refine ⟨g,hg.1,?_⟩
  intro j
  cases j with
  | none => exact hg.2
  | some k => exact hw k

theorem shatters_injective {J : Type*} {G : Set (I → Option Bool)} {x : J → I}
    (hs : Shatters G x) : Function.Injective x := by
  classical
  intro j k eq
  by_contra hn
  let s : J → Bool := fun l => decide (l = j)
  obtain ⟨g,_,hg⟩ := hs s
  have hj := hg j
  have hk := hg k
  simp [s, Ne.symm hn] at hj hk
  rw [eq,hk] at hj
  contradiction

noncomputable def hit {J : Type*} (G : Set (I → Option Bool)) (x : J → I) : ℝ := by
  classical
  exact if Shatters G x then 1 else 0

theorem hit_nonneg {J : Type*} (G : Set (I → Option Bool)) (x : J → I) :
    0 ≤ hit G x := by
  unfold hit
  split <;> simp

theorem hit_split {J : Type*} (G : Set (I → Option Bool)) (x : J → I) (i : I) :
    hit (child G i true) x + hit (child G i false) x ≤ hit G x + hit G (extend x i) := by
  classical
  by_cases hp : Shatters (child G i true) x <;> by_cases hm : Shatters (child G i false) x
  · simp [hit, hp, hm, shatters_child hp, shatters_extend hp hm]
  · simpa [hit, hp, hm, shatters_child hp] using hit_nonneg G (extend x i)
  · simpa [hit, hp, hm, shatters_child hm] using hit_nonneg G (extend x i)
  · simpa [hit, hp, hm] using add_nonneg (hit_nonneg G x) (hit_nonneg G (extend x i))

theorem weighted_hit_split {J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (G : Set (I → Option Bool)) (w : (J → I) → ℝ) (hw : ∀ x, 0 ≤ w x) (i : I) :
    (∑ x, w x * hit (child G i true) x) + (∑ x, w x * hit (child G i false) x) ≤
      (∑ x, w x * hit G x) + (∑ x, w x * hit G (extend x i)) := by
  classical
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  simp_rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hit_split G x i) (hw x)

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.weighted_hit_split
#print axioms AbsolutePAC.Partial.shatters_injective

namespace AbsolutePAC.Partial

open scoped BigOperators

variable {I : Type*} [Fintype I]

def front {k : ℕ} (x : Fin k → I) (i : I) : Fin (k+1) → I :=
  Fin.cases i x

theorem shatters_front_iff {k : ℕ} (G : Set (I → Option Bool)) (x : Fin k → I) (i : I) :
    Shatters G (front x i) ↔ Shatters G (extend x i) := by
  constructor
  · intro h s
    obtain ⟨g,hg,hw⟩ := h (front (I := Bool) (fun k => s (some k)) (s none))
    refine ⟨g,hg,?_⟩
    intro j
    cases j with
    | none => simpa [front,extend] using hw 0
    | some k => simpa [front,extend] using hw k.succ
  · intro h s
    obtain ⟨g,hg,hw⟩ := h (fun j => j.elim (s 0) (fun k => s k.succ))
    refine ⟨g,hg,?_⟩
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa [front,extend] using hw none
    · simpa [front,extend] using hw (some k)

theorem front_hit_eq {k : ℕ} (G : Set (I → Option Bool)) (x : Fin k → I) (i : I) :
    hit G (front x i) = hit G (extend x i) := by
  classical
  simp [hit, shatters_front_iff]

def frontEquiv (k : ℕ) : I × (Fin k → I) ≃ (Fin (k+1) → I) where
  toFun p := front p.2 p.1
  invFun f := (f 0, fun j => f j.succ)
  left_inv := by intro p; rcases p with ⟨i,x⟩; simp [front]
  right_inv := by
    intro f; funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [front]

noncomputable def hits (G : Set (I → Option Bool)) (k : ℕ) : ℝ :=
  ∑ x : Fin k → I, hit G x

theorem hits_succ (G : Set (I → Option Bool)) (k : ℕ) :
    hits G (k+1) = ∑ i : I, ∑ x : Fin k → I, hit G (extend x i) := by
  unfold hits
  rw [← (frontEquiv k).sum_comp (hit G), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun x _ => front_hit_eq G x i

theorem hits_split (G : Set (I → Option Bool)) (k : ℕ) (i : I) :
    hits (child G i true) k + hits (child G i false) k ≤
      hits G k + ∑ x : Fin k → I, hit G (extend x i) := by
  simpa [hits] using weighted_hit_split G (fun _ : Fin k → I => 1)
    (fun _ => zero_le_one) i

noncomputable def probability (G : Set (I → Option Bool)) (k : ℕ) : ℝ :=
  hits G k / (Fintype.card I : ℝ)^k

noncomputable def extensionProbability (G : Set (I → Option Bool)) (k : ℕ) (i : I) : ℝ :=
  (∑ x : Fin k → I, hit G (extend x i)) / (Fintype.card I : ℝ)^k

theorem probability_split (G : Set (I → Option Bool)) (k : ℕ) (i : I) :
    probability (child G i true) k + probability (child G i false) k ≤
      probability G k + extensionProbability G k i := by
  unfold probability extensionProbability
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (hits_split G k i) (pow_nonneg (Nat.cast_nonneg _) _)

theorem probability_succ [Nonempty I] (G : Set (I → Option Bool)) (k : ℕ) :
    (∑ i : I, extensionProbability G k i) / Fintype.card I = probability G (k+1) := by
  unfold extensionProbability probability
  rw [← Finset.sum_div, hits_succ, div_div, pow_succ]

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.probability_split
#print axioms AbsolutePAC.Partial.probability_succ

namespace AbsolutePAC.Partial

open scoped BigOperators

variable {I : Type*} [Fintype I]

noncomputable def potential (G : Set (I → Option Bool)) (d : ℕ) (α : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d+1), α^k * probability G k

noncomputable def extPotential (G : Set (I → Option Bool)) (d : ℕ) (α : ℝ) (i : I) : ℝ :=
  ∑ k ∈ Finset.range (d+1), α^k * extensionProbability G k i

theorem potential_split (G : Set (I → Option Bool)) (d : ℕ) (α : ℝ)
    (hα : 0 ≤ α) (i : I) :
    potential (child G i true) d α + potential (child G i false) d α ≤
      potential G d α + extPotential G d α i := by
  unfold potential extPotential
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  simp_rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (probability_split G k i) (pow_nonneg hα _)

theorem mean_extPotential [Nonempty I] (G : Set (I → Option Bool)) (d : ℕ) (α : ℝ) :
    (∑ i : I, extPotential G d α i) / Fintype.card I =
      ∑ k ∈ Finset.range (d+1), α^k * probability G (k+1) := by
  unfold extPotential
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum, mul_div_assoc, probability_succ]

theorem cutoff_potential_identity [Nonempty I] (G : Set (I → Option Bool))
    (d : ℕ) (α : ℝ) (hα : α ≠ 0) (hzero : probability G 0 = 1)
    (hcut : probability G (d+1) = 0) :
    (∑ i : I, extPotential G d α i) / Fintype.card I = (potential G d α - 1) / α := by
  rw [mean_extPotential, eq_div_iff hα]
  unfold potential
  rw [Finset.sum_mul, Finset.sum_range_succ]
  simp only [hcut, mul_zero, zero_mul, add_zero]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, hzero, one_mul, add_sub_cancel_right]
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_succ]
  ring

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.potential_split
#print axioms AbsolutePAC.Partial.cutoff_potential_identity

namespace AbsolutePAC.Partial

open scoped BigOperators

variable {I : Type*} [Fintype I]

theorem many_large_minima (c : I → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hc : ∀ i, c i ≤ 1/2)
    (hs : (Fintype.card I : ℝ) * η < ∑ i, c i) :
    (Fintype.card I : ℝ) * η <
      ((Finset.univ.filter fun i => η/2 ≤ c i).card : ℝ) := by
  classical
  let G : Finset I := Finset.univ.filter fun i => η/2 ≤ c i
  have hsum : (∑ i, c i) ≤ (G.card : ℝ)/2 + (Fintype.card I : ℝ)*η/2 := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset I))
      (fun i _ => show c i ≤ (if i ∈ G then (1/2 : ℝ) else 0) + η/2 by
        by_cases hi : i ∈ G
        · rw [if_pos hi]
          linarith [hc i]
        · rw [if_neg hi]
          have hh : ¬ η/2 ≤ c i := fun hci => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩)
          linarith)
    rw [Finset.sum_add_distrib] at h
    have hconst : (∑ _ : I, η/2) = (Fintype.card I : ℝ) * η/2 := by
      simp [nsmul_eq_mul,mul_div_assoc]
    rw [hconst] at h
    have hind : (∑ i, (if i ∈ G then (1/2 : ℝ) else 0)) = (G.card : ℝ)/2 := by
      rw [← Finset.sum_filter]
      simp [nsmul_eq_mul, div_eq_mul_inv]
    linarith
  linarith

theorem exists_good_coordinate (G : Finset I) (W : I → ℝ) {η V : ℝ}
    (hη : 0 < η) (hV : 0 < V) (hn : (Fintype.card I : ℝ)*η < G.card)
    (hW : ∀ i, 0 ≤ W i)
    (hs : (∑ i, W i) ≤ (Fintype.card I : ℝ)*η*V/2) :
    ∃ i ∈ G, W i ≤ V/2 := by
  classical
  by_contra! h
  have hG : (∑ i ∈ G, V/2) ≤ ∑ i ∈ G, W i :=
    Finset.sum_le_sum fun i hi => (h i hi).le
  have hans : (∑ i ∈ G, W i) ≤ ∑ i, W i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hW i)
  rw [Finset.sum_const,nsmul_eq_mul] at hG
  have hlt := mul_lt_mul_of_pos_right hn (show 0 < V/2 by linarith)
  nlinarith only [hG.trans (hans.trans hs),hlt]

theorem smaller_child_contracts {vp vm V W : ℝ}
    (hs : vp + vm ≤ V + W) (hw : W ≤ V/2) :
    min vp vm ≤ 3*V/4 := by
  have hp := min_le_left vp vm
  have hm := min_le_right vp vm
  linarith

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.many_large_minima
#print axioms AbsolutePAC.Partial.exists_good_coordinate
#print axioms AbsolutePAC.Partial.smaller_child_contracts

namespace AbsolutePAC.Partial

open scoped BigOperators

variable {I : Type*} [Fintype I]

theorem probability_zero_of_no_shattering (G : Set (I → Option Bool)) (k : ℕ)
    (hk : ∀ x : Fin k → I, ¬ Shatters G x) : probability G k = 0 := by
  classical
  simp [probability,hits,hit,hk]

theorem probability_emptyList (G : Set (I → Option Bool)) (hG : G.Nonempty) :
    probability G 0 = 1 := by
  classical
  have hh (x : Fin 0 → I) : Shatters G x := by
    intro s
    obtain ⟨g,hg⟩ := hG
    exact ⟨g,hg,fun j => Fin.elim0 j⟩
  simp [probability,hits,hit,hh,Fintype.card_fun]

theorem extensionProbability_nonneg (G : Set (I → Option Bool)) (k : ℕ) (i : I) :
    0 ≤ extensionProbability G k i := by
  unfold extensionProbability
  exact div_nonneg (Finset.sum_nonneg fun _ _ => hit_nonneg _ _)
    (pow_nonneg (Nat.cast_nonneg _) _)

theorem extPotential_nonneg (G : Set (I → Option Bool)) (d : ℕ) (α : ℝ)
    (hα : 0 ≤ α) (i : I) : 0 ≤ extPotential G d α i := by
  unfold extPotential
  exact Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hα _) (extensionProbability_nonneg G k i)

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.probability_emptyList
#print axioms AbsolutePAC.Partial.probability_zero_of_no_shattering

namespace AbsolutePAC.Partial

open scoped BigOperators

variable {I : Type*} [Fintype I]

theorem probability_nonneg (G : Set (I → Option Bool)) (k : ℕ) :
    0 ≤ probability G k := by
  unfold probability hits
  exact div_nonneg (Finset.sum_nonneg fun _ _ => hit_nonneg _ _)
    (pow_nonneg (Nat.cast_nonneg _) _)

theorem one_le_potential (G : Set (I → Option Bool)) (hG : G.Nonempty)
    (d : ℕ) (α : ℝ) (hα : 0 ≤ α) : 1 ≤ potential G d α := by
  have hzero : (0 : ℕ) ∈ Finset.range (d+1) := by simp
  have h := Finset.single_le_sum (f := fun k => α^k * probability G k)
    (fun k _ => mul_nonneg (pow_nonneg hα _) (probability_nonneg G k)) hzero
  simpa [potential, probability_emptyList G hG] using h

theorem entropy_split_coordinate [Nonempty I] (G : Set (I → Option Bool)) (hG : G.Nonempty)
    (d : ℕ) {η : ℝ} (hη : 0 < η)
    (hcut : ∀ x : Fin (d+1) → I, ¬ Shatters G x)
    (c : I → ℝ) (hc : ∀ i, c i ≤ 1/2)
    (hs : (Fintype.card I : ℝ) * η < ∑ i, c i) :
    ∃ i : I, η/2 ≤ c i ∧
      min (potential (child G i true) d (2/η)) (potential (child G i false) d (2/η))
        ≤ 3 * potential G d (2/η) / 4 := by
  classical
  let α : ℝ := 2/η
  let V := potential G d α
  let W := extPotential G d α
  have hα : 0 < α := div_pos (by norm_num) hη
  have hV : 0 < V := lt_of_lt_of_le (by norm_num) (one_le_potential G hG d α hα.le)
  have hm : (∑ i, W i) / Fintype.card I = (V-1)/α :=
    cutoff_potential_identity G d α hα.ne' (probability_emptyList G hG)
      (probability_zero_of_no_shattering G (d+1) hcut)
  have hcI : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum : (∑ i, W i) ≤ (Fintype.card I : ℝ)*η*V/2 := by
    have hm' := (div_eq_iff hcI.ne').mp hm
    rw [hm']
    dsimp [α]
    have he : (V-1)/(2/η) * (Fintype.card I : ℝ) =
        (Fintype.card I : ℝ)*η*(V-1)/2 := by field_simp [hη.ne'] <;> ring
    rw [he]
    have hnon : 0 ≤ (Fintype.card I : ℝ)*η := mul_nonneg hcI.le hη.le
    nlinarith
  let Good := (Finset.univ : Finset I).filter fun i => η/2 ≤ c i
  obtain ⟨i,hi,hw⟩ := exists_good_coordinate Good W hη hV
    (many_large_minima c hη.le hc hs) (extPotential_nonneg G d α hα.le) hsum
  exact ⟨i, (Finset.mem_filter.mp hi).2,
    smaller_child_contracts (potential_split G d α hα.le i) hw⟩

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.entropy_split_coordinate

namespace AbsolutePAC.Partial

open scoped BigOperators

variable {I : Type*} [Fintype I]

theorem hit_mono {J : Type*} {G H : Set (I → Option Bool)}
    (hGH : G ⊆ H) (x : J → I) : hit G x ≤ hit H x := by
  classical
  by_cases hx : Shatters G x
  · simp [hit,hx,shatters_mono hGH hx]
  · simpa [hit,hx] using hit_nonneg H x

theorem potential_mono {G H : Set (I → Option Bool)} (hGH : G ⊆ H) (d : ℕ)
    (α : ℝ) (hα : 0 ≤ α) : potential G d α ≤ potential H d α := by
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hα _)
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hit_mono hGH x)
    (pow_nonneg (Nat.cast_nonneg _) _)

theorem probability_le_one [Nonempty I] (G : Set (I → Option Bool)) (k : ℕ) :
    probability G k ≤ 1 := by
  have hc : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold probability hits
  apply (div_le_iff₀ (pow_pos hc _)).mpr
  have hhit (x : Fin k → I) : hit G x ≤ 1 := by unfold hit; split <;> simp
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k → I))) (fun x _ => hhit x)
  simpa [Fintype.card_fun] using h

theorem sum_geometric_le_power (α : ℝ) (hα : 0 ≤ α) (d : ℕ) :
    (∑ k ∈ Finset.range (d+1), α^k) ≤ (1+α)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ,pow_succ (1+α)]
    have hp : α^d ≤ (1+α)^d :=
      pow_le_pow_left₀ hα (by linarith) _
    have hm := mul_le_mul_of_nonneg_right hp hα
    rw [pow_succ α] at *
    nlinarith only [ih,hm]

theorem potential_upper [Nonempty I] (G : Set (I → Option Bool)) (d : ℕ)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/2) :
    potential G d (2/η) ≤ (4/η)^d := by
  have hα : 0 ≤ (2 : ℝ)/η := div_nonneg (by norm_num) hη.le
  calc
    _ ≤ ∑ k ∈ Finset.range (d+1), (2/η)^k := by
      exact Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (pow_nonneg hα _)
        (probability_le_one G k)
    _ ≤ (1+2/η)^d := sum_geometric_le_power _ hα d
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by linarith) _ d
      rw [le_div_iff₀ hη]
      have hcancel : 2/η*η = (2 : ℝ) := div_mul_cancel₀ _ hη.ne'
      nlinarith

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.potential_upper
#print axioms AbsolutePAC.Partial.potential_mono
