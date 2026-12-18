import Mathlib.Data.Real.Archimedean
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace CriticalEntropy

def Cube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc (-1:ℝ) 1}

def FatShatters {n : ℕ} (V : Set (Fin n → ℝ)) (γ : ℝ) (I : Finset (Fin n)) : Prop :=
  ∃ a : Fin n → ℝ, ∀ signs : Fin n → Bool, ∃ x ∈ V, ∀ i ∈ I,
    if signs i then γ/2 ≤ x i - a i else γ/2 ≤ a i - x i

noncomputable def fatDim {n : ℕ} (V : Set (Fin n → ℝ)) (γ : ℝ) : ℕ :=
  by
    classical
    exact ((Finset.univ.filter fun I : Finset (Fin n) => FatShatters V γ I).image
      Finset.card).sup id

def sqEuclidean {n : ℕ} (x z : Fin n → ℝ) : ℝ :=
  ∑ i, (x i-z i)^2

def Covers {n : ℕ} (V : Set (Fin n → ℝ)) (r : ℝ) (k : ℕ) (isOpen : Bool) : Prop :=
  ∃ z : Fin k → Fin n → ℝ, ∀ x ∈ V, ∃ j,
    if isOpen then sqEuclidean x (z j) < (n:ℝ)*r^2
    else sqEuclidean x (z j) ≤ (n:ℝ)*r^2

/-- Target for the theorem, stated without an off-domain convention for log ∞. -/
def SingleLogTarget : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
    ∀ (V : Set (Fin n → ℝ)), V.Nonempty → V ⊆ Cube n →
      ∀ (γ ε : ℝ), 0 < γ → γ ≤ 2 → 0 < ε → ε < 1 →
        ∃ k : ℕ, 0 < k ∧
          Covers V (γ/2+ε) k true ∧
          Real.log (k:ℝ) ≤ C * (fatDim V γ : ℝ) * Real.log (Real.exp 1/ε)

def finRow (m : ℕ) (t : Fin (m+1)) (j : Fin m) : ℝ :=
  if (j:ℕ) < (t:ℕ) then 1 else -1

def chain (m : ℕ) : Set (Fin m → ℝ) := Set.range (finRow m)

theorem chain_shatters_zero {m : ℕ} (hm : 0 < m) {γ : ℝ} (hγ : γ ≤ 2) :
    FatShatters (chain m) γ {⟨0,hm⟩} := by
  let i : Fin m := ⟨0,hm⟩
  refine ⟨fun _ => 0, ?_⟩
  intro b
  cases hbi : b i
  · refine ⟨finRow m 0, ⟨0,rfl⟩, ?_⟩
    intro j hj
    have hj' : j = i := Finset.mem_singleton.mp hj
    subst j
    simp [i, finRow, hbi, show b ⟨0,hm⟩ = false from hbi]
    linarith
  · let t : Fin (m+1) := ⟨m,Nat.lt_succ_self m⟩
    refine ⟨finRow m t, ⟨t,rfl⟩, ?_⟩
    intro j hj
    have hj' : j = i := Finset.mem_singleton.mp hj
    subst j
    simp [i, t, finRow, hm, show b ⟨0,hm⟩ = true from hbi]
    linarith

theorem chain_shattered_subsingleton {m : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {I : Finset (Fin m)} (hI : FatShatters (chain m) γ I) :
    ∀ i ∈ I, ∀ j ∈ I, i = j := by
  classical
  obtain ⟨a, ha⟩ := hI
  have thresholdBounds (i : Fin m) (hi : i ∈ I) : -1 + γ/2 ≤ a i ∧ a i ≤ 1-γ/2 := by
    obtain ⟨_,⟨s,rfl⟩,hs⟩ := ha (fun _ => false)
    obtain ⟨_,⟨t,rfl⟩,ht⟩ := ha (fun _ => true)
    specialize hs i hi
    specialize ht i hi
    simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceIte] at hs ht
    unfold finRow at hs ht
    split at hs <;> split at ht <;> constructor <;> linarith
  have noIncreasingPair (i j : Fin m) (hi : i ∈ I) (hj : j ∈ I) (hij : i < j) : False := by
    have hne : j ≠ i := ne_of_gt hij
    obtain ⟨_,⟨t,rfl⟩,ht⟩ := ha (fun k => decide (k ≠ i))
    have hs := ht i hi
    have hu := ht j hj
    simp [finRow, hne] at hs hu
    have hib := (thresholdBounds i hi).2
    have hjb := (thresholdBounds j hj).1
    have hit : ¬(i:ℕ) < (t:ℕ) := by
      intro hh
      simp [hh] at hs
      linarith
    have hjt : (j:ℕ) < (t:ℕ) := by
      by_contra hh
      simp [hh] at hu
      linarith
    exact hit (lt_trans hij hjt)
  intro i hi j hj
  rcases lt_trichotomy i j with h | h | h
  · exact (noIncreasingPair i j hi hj h).elim
  · exact h
  · exact (noIncreasingPair j i hj hi h).elim


theorem card_le_fatDim {n : ℕ} {V : Set (Fin n → ℝ)} {γ : ℝ} {I : Finset (Fin n)}
    (h : FatShatters V γ I) : I.card ≤ fatDim V γ := by
  classical
  unfold fatDim
  exact Finset.le_sup (f := fun k : ℕ => k) (Finset.mem_image.mpr ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)

theorem fatDim_chain {m : ℕ} (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ ≤ 2) :
    fatDim (chain m) γ = 1 := by
  classical
  apply le_antisymm
  · unfold fatDim
    apply Finset.sup_le
    intro k hk
    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.card_le_one.mpr (chain_shattered_subsingleton hγ (Finset.mem_filter.mp hI).2)
  · simpa using card_le_fatDim (chain_shatters_zero hm hγ2)

#print axioms fatDim_chain

theorem covers_one_of_fatDim_zero {n : ℕ} (hn : 0 < n) {V : Set (Fin n → ℝ)}
    (hV : V.Nonempty) (hCube : V ⊆ Cube n) {γ ε : ℝ} (hγ : 0 < γ)
    (hε : 0 < ε) (h0 : fatDim V γ = 0) :
    Covers V (γ/2+ε) 1 true := by
  classical
  have close (i : Fin n) {x y : Fin n → ℝ} (hx : x ∈ V) (hy : y ∈ V) :
      x i - y i ≤ γ := by
    by_contra! h
    have hI : FatShatters V γ {i} := by
      refine ⟨fun j => (x j+y j)/2, ?_⟩
      intro b
      by_cases hb : b i = true
      · refine ⟨x,hx, ?_⟩
        intro j hj
        rw [Finset.mem_singleton.mp hj, if_pos hb]
        linarith
      · refine ⟨y,hy, ?_⟩
        intro j hj
        rw [Finset.mem_singleton.mp hj, if_neg hb]
        linarith
    have hh := card_le_fatDim hI
    simp [h0] at hh
  let E (i : Fin n) : Set ℝ := (fun x => x i) '' V
  have hne (i : Fin n) : (E i).Nonempty := hV.image _
  have hA (i : Fin n) : BddAbove (E i) := ⟨1, by
    rintro _ ⟨x,hx,rfl⟩
    exact (hCube hx i).2⟩
  have hB (i : Fin n) : BddBelow (E i) := ⟨-1, by
    rintro _ ⟨x,hx,rfl⟩
    exact (hCube hx i).1⟩
  have span (i : Fin n) : sSup (E i) - sInf (E i) ≤ γ := by
    have h (x : ℝ) (hx : x ∈ E i) : x - γ ≤ sInf (E i) := by
      apply le_csInf (hne i)
      rintro _ ⟨b,hb,rfl⟩
      obtain ⟨a,ha,rfl⟩ := hx
      linarith [close i ha hb]
    have h' : sSup (E i) ≤ sInf (E i)+γ :=
      csSup_le (hne i) (fun x hx => by linarith [h x hx])
    linarith
  let z (i : Fin n) := (sSup (E i) + sInf (E i))/2
  refine ⟨fun _ => z, fun x hx => ⟨0, ?_⟩⟩
  change sqEuclidean x z < _
  have hp (i : Fin n) : (x i-z i)^2 ≤ (γ/2)^2 := by
    have hi : x i ∈ E i := ⟨x,hx,rfl⟩
    have hL := csInf_le (hB i) hi
    have hU := le_csSup (hA i) hi
    have hpos : 0 ≤ γ/2 + (x i-z i) := by dsimp [z]; linarith [span i]
    have hneg : 0 ≤ γ/2 - (x i-z i) := by dsimp [z]; linarith [span i]
    nlinarith [mul_nonneg hpos hneg]
  have hsum : sqEuclidean x z ≤ ∑ _ : Fin n, (γ/2)^2 := Finset.sum_le_sum (fun i _ => hp i)
  simp at hsum
  have hs : (γ/2)^2 < (γ/2+ε)^2 := by nlinarith [mul_pos hγ hε]
  exact hsum.trans_lt (mul_lt_mul_of_pos_left hs (by exact_mod_cast hn))

#print axioms covers_one_of_fatDim_zero
end CriticalEntropy
