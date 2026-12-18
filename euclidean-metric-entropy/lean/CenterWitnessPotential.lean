import Discrete
import FiniteLaw
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CenterStatement

-- Source: CenterPatternInjection

namespace CenterCount

def setSign {J : Type*} [DecidableEq J] (j : J) (b : Bool) (f : J → Bool) :
    J → Bool := fun t => if t = j then b else f t

theorem extend_pattern_disjoint_count {J : Type*} [DecidableEq J]
    (j : J) (Y Z V : Finset (J → Bool))
    (hy : ∀ f ∈ Y, f j = false)
    (hz : ∀ f ∈ Z, f j = false)
    (hY : ∀ f ∈ Y, setSign j false f ∈ V)
    (hZ : ∀ f ∈ Z, setSign j true f ∈ V) :
    Y.card + Z.card ≤ V.card := by
  classical
  have inj (b : Bool) (L : Finset (J → Bool)) (h : ∀ f ∈ L, f j = false) :
      Set.InjOn (setSign j b) (L : Set (J → Bool)) := by
    intro f hf g hg he
    funext t
    by_cases ht : t = j
    · subst t
      exact (h f hf).trans (h g hg).symm
    · simpa [setSign, ht] using congrFun he t
  let A := Y.image (setSign j false)
  let B := Z.image (setSign j true)
  have hA : A ⊆ V := by
    intro w hw
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hw
    exact hY f hf
  have hB : B ⊆ V := by
    intro w hw
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hw
    exact hZ f hf
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w ha hb
    obtain ⟨f, hf, he⟩ := Finset.mem_image.mp ha
    obtain ⟨g, hg, hg'⟩ := Finset.mem_image.mp hb
    have he' := congrFun (he.trans hg'.symm) j
    simp [setSign] at he'
  rw [← Finset.card_image_of_injOn (inj false Y hy),
      ← Finset.card_image_of_injOn (inj true Z hz)]
  change A.card + B.card ≤ V.card
  rw [← Finset.card_union_of_disjoint hd]
  exact Finset.card_le_card (Finset.union_subset hA hB)

end CenterCount
#print axioms CenterCount.extend_pattern_disjoint_count

-- Source: CenterState

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

def CanonicalPattern {J : Type*} (S : Finset J) (b : J → Bool) : Prop :=
  ∀ j, j ∉ S → b j = false

noncomputable def patternEvent {Row : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (S : Finset (Test m B)) (b : Test m B → Bool) :
    Finset Row := by
  classical
  exact signedEvent x (S.image (fun j => (j, b j)))

noncomputable def witnessSet {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) (H : Finset I)
    (E : I → Finset Row) (U S : Finset (Test m B)) (k : ℕ) :
    Finset (Test m B → Bool) := by
  classical
  exact Finset.univ.filter (fun b => S ⊆ U ∧ CanonicalPattern S b ∧
    ∃ h ∈ H, ((8 : ℝ) ^ (k + S.card))⁻¹ ≤ weightMass (P h) (E h ∩ patternEvent x S b))

noncomputable def potential {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) (H : Finset I)
    (E : I → Finset Row) (U : Finset (Test m B)) (k q : ℕ) : ℝ :=
  ∑ S ∈ U.powerset.filter (fun S => S.card ≤ k),
    (((witnessSet x P H E U S k).card : ℝ) / (3/2)^S.card)^q

theorem witnessSet_mono {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) {H H' : Finset I}
    {E E' : I → Finset Row} {U U' S : Finset (Test m B)} (k : ℕ)
    (hH : H' ⊆ H) (hU : U' ⊆ U) (he : ∀ h ∈ H', E' h ⊆ E h) :
    witnessSet x P H' E' U' S k ⊆ witnessSet x P H E U S k := by
  classical
  intro b hb
  simp only [witnessSet, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  obtain ⟨hs, hb, h, hh, hp⟩ := hb
  refine ⟨hs.trans hU, hb, h, hH hh, hp.trans (mass_mono (P h) ?_)⟩
  exact Finset.inter_subset_inter_right (he h hh)

theorem witness_subfamily_count {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) {H H' : Finset I}
    {E E' : I → Finset Row} {U U' S : Finset (Test m B)} (k : ℕ)
    (hH : H' ⊆ H) (hU : U' ⊆ U) (he : ∀ h ∈ H', E' h ⊆ E h) :
    (witnessSet x P H' E' U' S k).card ≤ (witnessSet x P H E U S k).card :=
  Finset.card_le_card (witnessSet_mono x P k hH hU he)

end CenterCount
#print axioms CenterCount.witnessSet_mono
#print axioms CenterCount.witness_subfamily_count

-- Source: CenterWitnessExtension

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

theorem mem_patternEvent {Row : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (S : Finset (Test m B)) (b : Test m B → Bool) (r : Row) :
    r ∈ patternEvent x S b ↔ ∀ j ∈ S, strictTest x j (b j) r := by
  classical
  simp only [patternEvent, signedEvent, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h j hj
    exact h (j, b j) (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
  · intro h j hj
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
    exact h t ht

theorem extend_pattern_event {Row : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (S : Finset (Test m B)) (b : Test m B → Bool)
    {j : Test m B} (hj : j ∉ S) (s : Bool) (r : Row) :
    r ∈ patternEvent x (insert j S) (setSign j s b) ↔
      r ∈ patternEvent x S b ∧ strictTest x j s r := by
  classical
  simp only [mem_patternEvent]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro t ht
      have ht' : t ≠ j := fun h => hj (h ▸ ht)
      simpa [setSign, ht'] using h t (Finset.mem_insert_of_mem ht)
    · simpa [setSign] using h j (Finset.mem_insert_self j S)
  · rintro ⟨hS, hj'⟩ t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · simpa [setSign] using hj'
    · have ht' : t ≠ j := fun h => hj (h ▸ ht)
      simpa [setSign, ht'] using hS t ht

/-- A child whose event imposes a fixed separating sign extends every
witnessed pattern into a distinct parent pattern with that sign. -/
theorem witness_extend_from_child {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row)
    {H H' : Finset I} {E E' : I → Finset Row}
    {U U' S : Finset (Test m B)} (k : ℕ)
    (hH : H' ⊆ H) (hU : U' ⊆ U) (he : ∀ h ∈ H', E' h ⊆ E h)
    {j : Test m B} (hj : j ∈ U) (hjS : j ∉ S) (s : Bool)
    (hsign : ∀ h ∈ H', ∀ r ∈ E' h, strictTest x j s r)
    {b : Test m B → Bool}
    (hb : b ∈ witnessSet x P H' E' U' S k) :
    setSign j s b ∈ witnessSet x P H E U (insert j S) k := by
  classical
  simp only [witnessSet, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  obtain ⟨hS, hb, h, hh, hp⟩ := hb
  refine ⟨Finset.insert_subset hj (hS.trans hU), ?_, h, hH hh, ?_⟩
  · intro t ht
    have ht' : t ≠ j := fun h => ht (h ▸ Finset.mem_insert_self j S)
    have ht'' : t ∉ S := fun h => ht (Finset.mem_insert_of_mem h)
    simp [setSign, ht', hb t ht'']
  · have hsub : E' h ∩ patternEvent x S b ⊆ E h ∩ patternEvent x (insert j S) (setSign j s b) := by
      intro r hr
      have hr' := Finset.mem_inter.mp hr
      exact Finset.mem_inter.mpr ⟨he h hh hr'.1,
        (extend_pattern_event x S b hjS s r).2 ⟨hr'.2, hsign h hh r hr'.1⟩⟩
    have hv := hp.trans (mass_mono (P h) hsub)
    rw [Finset.card_insert_of_not_mem hjS]
    have hx : (8 : ℝ) ^ (k + S.card) ≤ (8 : ℝ) ^ (k + (S.card + 1)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact (inv_anti₀ (by positivity) hx).trans hv

end CenterCount
#print axioms CenterCount.mem_patternEvent
#print axioms CenterCount.extend_pattern_event
#print axioms CenterCount.witness_extend_from_child

-- Source: CenterStableExtension

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

theorem signedEvent_mem {Row : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (S : Finset (Test m B × Bool)) (r : Row) :
    r ∈ signedEvent x S ↔ ∀ j ∈ S, strictTest x j.1 j.2 r := by
  classical
  simp only [signedEvent, Finset.mem_filter, Finset.mem_univ, true_and]

theorem signedEvent_union {Row : Type*} [Fintype Row] [DecidableEq Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (S T : Finset (Test m B × Bool)) :
    signedEvent x (S ∪ T) = signedEvent x S ∩ signedEvent x T := by
  ext r
  simp only [Finset.mem_inter, signedEvent_mem]
  constructor
  · intro h
    exact ⟨fun j hj => h j (Finset.mem_union_left T hj),
      fun j hj => h j (Finset.mem_union_right S hj)⟩
  · rintro ⟨hS,hT⟩ j hj
    exact (Finset.mem_union.mp hj).elim (hS j) (hT j)

/-- Large-side extension from the existing parent witness event.
No added test condition is imposed on the large child itself. -/
theorem witness_extend_large {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) {H : Finset I}
    {E : I → Finset Row} {U S : Finset (Test m B)} (k : ℕ)
    {j : Test m B} (hj : j ∈ U) (hjS : j ∉ S)
    {s : Bool} {b : Test m B → Bool} {h : I}
    (hH : h ∈ H) (hS : S ⊆ U) (hb : CanonicalPattern S b)
    (A : Finset (Test m B × Bool)) (hE : E h = signedEvent x A)
    (hP : ((8 : ℝ) ^ (k + S.card))⁻¹ ≤ weightMass (P h)
      (signedEvent x (A ∪ S.image (fun t => (t,b t)))))
    (hcond : weightMass (P h) (signedEvent x (A ∪ S.image (fun t => (t,b t)))) / 8
      ≤ weightMass (P h) (signedEvent x (insert (j,s) (A ∪ S.image (fun t => (t,b t)))))) :
    setSign j s b ∈ witnessSet x P H E U (insert j S) k := by
  classical
  have hsub : signedEvent x (insert (j,s) (A ∪ S.image (fun t => (t,b t)))) ⊆
      (E h ∩ patternEvent x (insert j S) (setSign j s b)) := by
    intro r hr
    rw [signedEvent_mem] at hr
    have hrA : r ∈ E h := by
      rw [hE, signedEvent_mem]
      exact fun t ht => hr t (Finset.mem_insert_of_mem (Finset.mem_union_left _ ht))
    have hrB : r ∈ patternEvent x S b := by
      rw [mem_patternEvent]
      intro t ht
      exact hr (t,b t) (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨t,ht,rfl⟩)))
    have hrj : strictTest x j s r := hr (j,s) (Finset.mem_insert_self _ _)
    exact Finset.mem_inter.mpr ⟨hrA,(extend_pattern_event x S b hjS s r).2 ⟨hrB,hrj⟩⟩
  simp only [witnessSet, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨Finset.insert_subset hj hS, ?_, h, hH, ?_⟩
  · intro t ht
    have ht' : t ≠ j := fun h => ht (h ▸ Finset.mem_insert_self j S)
    have ht'' : t ∉ S := fun h => ht (Finset.mem_insert_of_mem h)
    simp [setSign, ht', hb t ht'']
  · rw [Finset.card_insert_of_not_mem hjS]
    exact (extension_merit hP hcond).trans (mass_mono (P h) hsub)

end CenterCount
#print axioms CenterCount.signedEvent_union
#print axioms CenterCount.witness_extend_large

-- Source: CenterExtensionCounts

namespace CenterCount
open CriticalEntropy

theorem witness_canonical {Row I : Type*} [Fintype Row] {m B : ℕ}
    {x : Row → Fin m → ℕ} {P : I → FiniteLaw Row} {H : Finset I}
    {E : I → Finset Row} {U S : Finset (Test m B)} {k : ℕ}
    {b : Test m B → Bool} (hb : b ∈ witnessSet x P H E U S k) :
    CanonicalPattern S b := by
  classical
  simp only [witnessSet, Finset.mem_filter, Finset.mem_univ, true_and] at hb
  exact hb.2.1

theorem balanced_witness_count {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row)
    {H H₀ H₁ : Finset I} {E E₀ E₁ : I → Finset Row}
    {U U₀ U₁ S : Finset (Test m B)} (k : ℕ)
    (hH₀ : H₀ ⊆ H) (hH₁ : H₁ ⊆ H) (hU₀ : U₀ ⊆ U) (hU₁ : U₁ ⊆ U)
    (he₀ : ∀ h ∈ H₀, E₀ h ⊆ E h) (he₁ : ∀ h ∈ H₁, E₁ h ⊆ E h)
    {j : Test m B} (hj : j ∈ U) (hjS : j ∉ S)
    (hsgn₀ : ∀ h ∈ H₀, ∀ r ∈ E₀ h, strictTest x j false r)
    (hsgn₁ : ∀ h ∈ H₁, ∀ r ∈ E₁ h, strictTest x j true r) :
    (witnessSet x P H₀ E₀ U₀ S k).card + (witnessSet x P H₁ E₁ U₁ S k).card ≤
      (witnessSet x P H E U (insert j S) k).card := by
  classical
  apply extend_pattern_disjoint_count j
  · intro b hb
    exact witness_canonical hb j hjS
  · intro b hb
    exact witness_canonical hb j hjS
  · intro b hb
    exact witness_extend_from_child x P k hH₀ hU₀ he₀ hj hjS false hsgn₀ hb
  · intro b hb
    exact witness_extend_from_child x P k hH₁ hU₁ he₁ hj hjS true hsgn₁ hb

/-- Counts the true small-branch extensions and the preselected good
large-side witness extensions without assuming both children narrow. -/
theorem asymmetric_witness_count {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row)
    {H H₁ : Finset I} {E E₁ : I → Finset Row}
    {U U₁ S : Finset (Test m B)} (k : ℕ)
    (hH₁ : H₁ ⊆ H) (hU₁ : U₁ ⊆ U) (he₁ : ∀ h ∈ H₁, E₁ h ⊆ E h)
    {j : Test m B} (hj : j ∈ U) (hjS : j ∉ S) {s : Bool}
    (hsgn₁ : ∀ h ∈ H₁, ∀ r ∈ E₁ h, strictTest x j s r)
    (G : Finset (Test m B → Bool)) (hG : G ⊆ witnessSet x P H E U S k)
    (hgood : ∀ b ∈ G, setSign j (!s) b ∈ witnessSet x P H E U (insert j S) k) :
    (witnessSet x P H₁ E₁ U₁ S k).card + G.card ≤
      (witnessSet x P H E U (insert j S) k).card := by
  classical
  have hcan₁ : ∀ b ∈ witnessSet x P H₁ E₁ U₁ S k, b j = false :=
    fun b hb => witness_canonical hb j hjS
  have hcanG : ∀ b ∈ G, b j = false := fun b hb => witness_canonical (hG hb) j hjS
  have hsmall : ∀ b ∈ witnessSet x P H₁ E₁ U₁ S k,
      setSign j s b ∈ witnessSet x P H E U (insert j S) k :=
    fun b hb => witness_extend_from_child x P k hH₁ hU₁ he₁ hj hjS s hsgn₁ hb
  cases s
  · exact extend_pattern_disjoint_count j _ _ _ hcan₁ hcanG hsmall hgood
  · rw [add_comm]
    exact extend_pattern_disjoint_count j _ _ _ hcanG hcan₁ hgood hsmall

end CenterCount
#print axioms CenterCount.balanced_witness_count
#print axioms CenterCount.asymmetric_witness_count

-- Source: CenterPreselection

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

theorem preselect_core {B I : Type*} (all : Finset B) (H H' : Finset I)
    (valid : B → I → Prop) (hsub : H' ⊆ H)
    (hA : ∀ b ∈ all, ∃ h ∈ H, valid b h)
    :
    ∃ pick : {b : B // b ∈ all} → I,
      (∀ b, pick b ∈ H ∧ valid b.val (pick b)) ∧
      (∀ b, (∃ h ∈ H', valid b.val h) → pick b ∈ H') := by
  classical
  let pick (b : {b : B // b ∈ all}) :=
    if hh : ∃ h ∈ H', valid b.val h then Classical.choose hh else
      Classical.choose (hA b.val b.property)
  refine ⟨pick, ?_, ?_⟩
  · intro b
    by_cases hh : ∃ h ∈ H', valid b.val h
    · rw [show pick b = Classical.choose hh by simp [pick, hh]]
      exact ⟨hsub (Classical.choose_spec hh).1,(Classical.choose_spec hh).2⟩
    · rw [show pick b = Classical.choose (hA b.val b.property) by simp [pick, hh]]
      exact Classical.choose_spec (hA b.val b.property)
  · intro b hb
    rw [show pick b = Classical.choose hb by simp [pick, hb]]
    exact (Classical.choose_spec hb).1

open scoped Classical in
/-- A selector of parent witnesses is fixed before choosing the random
split. If a core center supports the pattern, the selector uses the core. -/
theorem preselected_witnesses {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row)
    {H H' : Finset I} {E : I → Finset Row}
    {U U' S : Finset (Test m B)} (k : ℕ) (hsub : H' ⊆ H) :
    let all := witnessSet x P H E U S k
    let core := witnessSet x P H' E U' S k
    ∃ pick : {b : Test m B → Bool // b ∈ all} → I,
      (∀ b, pick b ∈ H ∧ ((8 : ℝ) ^ (k + S.card))⁻¹ ≤
        weightMass (P (pick b)) (E (pick b) ∩ patternEvent x S b.val)) ∧
      (∀ b, b.val ∈ core → pick b ∈ H') := by
  classical
  dsimp
  let valid (b : Test m B → Bool) (i : I) :=
    ((8 : ℝ) ^ (k + S.card))⁻¹ ≤ weightMass (P i) (E i ∩ patternEvent x S b)
  have hex {G : Finset I} {V : Finset (Test m B)} :
      ∀ b ∈ witnessSet x P G E V S k, ∃ i ∈ G, valid b i := by
    intro b hb
    simp only [witnessSet, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact hb.2.2
  obtain ⟨f,hf,hf'⟩ := preselect_core (witnessSet x P H E U S k)
    H H' valid hsub hex
  exact ⟨f,hf,fun b hb => hf' b (hex b.val hb)⟩

end CenterCount
#print axioms CenterCount.preselect_core
#print axioms CenterCount.preselected_witnesses

-- Source: CenterProfile

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

open scoped Classical in
def IsErrorProfile {Row : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (c : Fin m → Fin B) (P : FiniteLaw Row)
    (E : Finset Row) (δ σ : ℝ) (e : Fin m → ℝ) : Prop :=
    (∀ i, 0 ≤ e i ∧ e i ≤ 10 * (B : ℝ)) ∧
    (∑ i, e i ^ 2) / (m : ℝ) ≤ δ * σ ∧
    ∀ j : Test m B, e j.1 < |centerVal c j.1 - (j.2.val.val : ℝ)| →
      weightMass P (E ∩ signedEvent x {(j, decide ((j.2.val.val : ℝ) < centerVal c j.1))})
        ≥ weightMass P E / 8

/-- Profiles may be fixed on ambient events before sampling the table;
different sign specifications of the same event require no new choice. -/
theorem choose_profiles_on_events {Row : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (c : Fin m → Fin B) (P : FiniteLaw Row)
    (threshold δ σ : ℝ) (h : HereditarySignStable x c P threshold δ σ) :
    ∃ profile : Finset Row → Fin m → ℝ, ∀ E : Finset Row,
      (∃ S : Finset (Test m B × Bool), signedEvent x S = E) →
      threshold ≤ weightMass P E → IsErrorProfile x c P E δ σ (profile E) := by
  classical
  have he (E : Finset Row) (hE : ∃ S : Finset (Test m B × Bool), signedEvent x S = E)
      (hP : threshold ≤ weightMass P E) : ∃ e, IsErrorProfile x c P E δ σ e := by
    obtain ⟨S, rfl⟩ := hE
    obtain ⟨e, h₀, h₁, h₂⟩ := h S hP
    refine ⟨e, h₀, h₁, ?_⟩
    intro j hj
    rw [← signedEvent_union]
    have hh : S ∪ {(j, decide ((j.2.val.val : ℝ) < centerVal c j.1))} =
        insert (j, decide ((j.2.val.val : ℝ) < centerVal c j.1)) S := by
      ext t
      simp [or_comm]
    rw [hh]
    exact h₂ j hj
  let profile (E : Finset Row) :=
    if hE : (∃ S : Finset (Test m B × Bool), signedEvent x S = E) ∧
        threshold ≤ weightMass P E then Classical.choose (he E hE.1 hE.2) else fun _ => 0
  refine ⟨profile,?_⟩
  intro E hE hP
  have H := Classical.choose_spec (he E hE hP)
  simpa [profile, hE,hP] using H

end CenterCount
#print axioms CenterCount.choose_profiles_on_events

-- Source: CenterTableEvents

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

def testToAmbient {m N B : ℕ} (table : Fin N → Fin m) (j : Test N B) : Test m B :=
  (table j.1, j.2)

def signedTestToAmbient {m N B : ℕ} (table : Fin N → Fin m)
    (j : Test N B × Bool) : Test m B × Bool :=
  (testToAmbient table j.1, j.2)

theorem table_event_projection {Row : Type*} [Fintype Row] {m N B : ℕ}
    (table : Fin N → Fin m) (x : Row → Fin m → ℕ)
    (S : Finset (Test N B × Bool)) :
    signedEvent (fun r => x r ∘ table) S =
      signedEvent x (S.image (signedTestToAmbient table)) := by
  classical
  ext r
  rw [signedEvent_mem, signedEvent_mem]
  constructor
  · intro h j hj
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
    exact h t ht
  · intro h j hj
    exact h (signedTestToAmbient table j) (Finset.mem_image.mpr ⟨j,hj,rfl⟩)

theorem table_event_projects_using_only_queried_slots {m N B : ℕ}
    (u v : Fin N → Fin m) (S : Finset (Test N B × Bool))
    (heq : ∀ j ∈ S, u j.1.1 = v j.1.1) :
    S.image (signedTestToAmbient u) = S.image (signedTestToAmbient v) := by
  classical
  ext t
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j,hj,by simp only [signedTestToAmbient, testToAmbient, heq j hj]⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j,hj,by simp only [signedTestToAmbient, testToAmbient, heq j hj]⟩

/-- The actual post-sampling checks of the paper. Profiles are fixed on
ambient signed events before any random choice of the table. -/
def IsGoodTable {Row I : Type*} [Fintype Row] {m N B : ℕ}
    (table : Fin N → Fin m) (x : Row → Fin m → ℕ)
    (c : I → Fin m → Fin B) (P : I → FiniteLaw Row)
    (e : I → Finset Row → Fin m → ℝ) (k : ℕ) (δ σ : ℝ) : Prop :=
  (∀ i j, i ≠ j → σ/2 <
    (∑ t, (centerVal (c i) (table t) - centerVal (c j) (table t))^2) / (N : ℝ)) ∧
  (∀ i (S : Finset (Test N B × Bool)), S.card ≤ 2*k →
    let event := signedEvent (fun r => x r ∘ table) S
    ((8 : ℝ)^(2*k))⁻¹ ≤ weightMass (P i) event →
    (∑ t, (e i event (table t))^2) / (N : ℝ) ≤ δ*σ)

end CenterCount
#print axioms CenterCount.table_event_projection
#print axioms CenterCount.table_event_projects_using_only_queried_slots

-- Source: CenterPotential

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

theorem potential_mono {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row)
    {H H' : Finset I} {E E' : I → Finset Row} {U U' : Finset (Test m B)}
    (k q : ℕ)
    (hH : H' ⊆ H) (hU : U' ⊆ U) (he : ∀ h ∈ H', E' h ⊆ E h) :
    potential x P H' E' U' k q ≤ potential x P H E U k q := by
  classical
  unfold potential
  have hs : U'.powerset.filter (fun S => S.card ≤ k) ⊆
      U.powerset.filter (fun S => S.card ≤ k) := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    exact ⟨hS.1.trans hU,hS.2⟩
  refine le_trans (Finset.sum_le_sum (fun S _ => ?_))
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun S _ _ => by positivity))
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast witness_subfamily_count x P (S := S) k hH hU he

theorem potential_ge_one {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row)
    {H : Finset I} {E : I → Finset Row} {U : Finset (Test m B)}
    (k q : ℕ) {h : I} (hh : h ∈ H)
    (hm : ((8 : ℝ) ^ k)⁻¹ ≤ weightMass (P h) (E h)) :
    1 ≤ potential x P H E U k q := by
  classical
  have hmem : (fun _ => false) ∈ witnessSet x P H E U ∅ k := by
    simp only [witnessSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Finset.empty_subset _, fun _ _ => rfl, h, hh, ?_⟩
    simpa [patternEvent, signedEvent] using hm
  have hc : (1 : ℝ) ≤ ((witnessSet x P H E U ∅ k).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (⟨_, hmem⟩ : (witnessSet x P H E U ∅ k).Nonempty)
  have hs : (∅ : Finset (Test m B)) ∈ U.powerset.filter (fun S => S.card ≤ k) := by simp
  unfold potential
  have hsingle := Finset.single_le_sum (f := fun S : Finset (Test m B) =>
    (((witnessSet x P H E U S k).card : ℝ) / (3/2)^S.card)^q)
    (fun S _ => by positivity : ∀ S ∈ U.powerset.filter (fun S => S.card ≤ k),
      0 ≤ (((witnessSet x P H E U S k).card : ℝ) / (3/2)^S.card)^q) hs
  refine le_trans ?_ hsingle
  simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hc q

end CenterCount
#print axioms CenterCount.potential_mono
#print axioms CenterCount.potential_ge_one

-- Source: CenterSupport

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

theorem witness_set_empty_of_outside {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) (H : Finset I)
    (E : I → Finset Row) {U S : Finset (Test m B)} (k : ℕ) (h : ¬ S ⊆ U) :
    witnessSet x P H E U S k = ∅ := by
  classical
  ext b
  simp [witnessSet, h]

/-- Enlarge the summation index for a child to a common parent test pool.
Witnesses outside the child's own varying support remain zero. -/
theorem potential_extend_tests {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) (H : Finset I)
    (E : I → Finset Row) {U V : Finset (Test m B)} (k q : ℕ)
    (hq : q ≠ 0) (hUV : U ⊆ V) :
    potential x P H E U k q =
      ∑ S ∈ V.powerset.filter (fun S => S.card ≤ k),
        (((witnessSet x P H E U S k).card : ℝ) / (3/2)^S.card)^q := by
  classical
  unfold potential
  have hs : U.powerset.filter (fun S => S.card ≤ k) ⊆
      V.powerset.filter (fun S => S.card ≤ k) := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    exact ⟨hS.1.trans hUV,hS.2⟩
  apply Finset.sum_subset hs
  intro S hS hout
  have ho : ¬ S ⊆ U := by
    intro hin
    exact hout (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hin, (Finset.mem_filter.mp hS).2⟩)
  rw [witness_set_empty_of_outside x P H E k ho]
  simp [hq]

end CenterCount
#print axioms CenterCount.witness_set_empty_of_outside
#print axioms CenterCount.potential_extend_tests

-- Source: CenterLevel

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

/-- The cardinality factor for a fixed level of the potential. -/
theorem potential_level_bound {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) (H : Finset I)
    (E : I → Finset Row) (U : Finset (Test m B))
    (k q s : ℕ) (M : ℝ)
    (hM : ∀ S ∈ U.powersetCard s, ((witnessSet x P H E U S k).card : ℝ) ≤ M) :
    (∑ S ∈ U.powersetCard s,
      (((witnessSet x P H E U S k).card : ℝ) / (3/2)^S.card)^q) ≤
      (U.card.choose s : ℝ) * (M / (3/2)^s)^q := by
  classical
  calc
    _ ≤ ∑ S ∈ U.powersetCard s, (M / (3/2)^s)^q := by
      apply Finset.sum_le_sum
      intro S hS
      rw [(Finset.mem_powersetCard.mp hS).2]
      exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (hM S hS) (by positivity)) q
    _ = _ := by simp [Finset.card_powersetCard]

theorem potential_decompose_levels {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) (H : Finset I)
    (E : I → Finset Row) (U : Finset (Test m B)) (k q : ℕ) :
    potential x P H E U k q =
      ∑ s ∈ Finset.range (k+1), ∑ S ∈ U.powersetCard s,
        (((witnessSet x P H E U S k).card : ℝ) / (3/2)^S.card)^q := by
  classical
  unfold potential
  let D := U.powerset.filter (fun S => S.card ≤ k)
  let f := fun S : Finset (Test m B) =>
    (((witnessSet x P H E U S k).card : ℝ) / (3/2)^S.card)^q
  change (∑ S ∈ D, f S) = _
  have maps : ∀ S ∈ D, S.card ∈ Finset.range (k+1) := by
    intro S hS
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2)
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (k+1)) maps f]
  apply Finset.sum_congr rfl
  intro s hs
  have hs' : s ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
  congr 1
  ext S
  simp only [D, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨hU,_⟩,hC⟩
    exact ⟨hU,hC⟩
  · rintro ⟨hU,hC⟩
    exact ⟨⟨hU,hC.symm ▸ hs'⟩,hC⟩

end CenterCount
#print axioms CenterCount.potential_level_bound
#print axioms CenterCount.potential_decompose_levels
