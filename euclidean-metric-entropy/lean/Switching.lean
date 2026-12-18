import Mathlib.Tactic.FieldSimp
import Definitions
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace CriticalEntropy

def row (m t : ℕ) (j : ℕ) : ℝ := if j < t then 1 else -1

def energy (m : ℕ) (x z : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, (x j - z j)^2

def chainCover (m k : ℕ) (r : ℝ) : Prop :=
  ∃ z : Fin k → ℕ → ℝ, ∀ t : Fin (m+1), ∃ a, energy m (row m t) (z a) ≤ (m : ℝ)*r^2

private theorem span_indicator {m s t : ℕ} (hst : s ≤ t) (ht : t ≤ m) :
    (∑ j ∈ Finset.range m, if s ≤ j ∧ j < t then (1:ℝ) else 0) =
      ((t-s : ℕ) : ℝ) := by
  classical
  rw [← Finset.sum_filter]
  have hf : (Finset.range m).filter (fun j => s ≤ j ∧ j < t) = Finset.Ico s t := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hf]
  simp

theorem cover_span {m s t : ℕ} {r : ℝ} (z : ℕ → ℝ)
    (hst : s ≤ t) (ht : t ≤ m)
    (hs : energy m (row m s) z ≤ (m : ℝ)*r^2)
    (hu : energy m (row m t) z ≤ (m : ℝ)*r^2) :
    t-s ≤ ⌊(m : ℝ)*r^2⌋₊ := by
  have h : (m : ℝ)*r^2 ≥ 0 := by positivity
  apply (Nat.le_floor_iff h).2
  have hsum : (∑ j ∈ Finset.range m, 2 * (if s ≤ j ∧ j < t then (1:ℝ) else 0)) ≤
      ∑ j ∈ Finset.range m, ((row m s j-z j)^2 + (row m t j-z j)^2) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j < s
    · have h' : j < t := by omega
      simp [row, hj, h', show ¬s ≤ j by omega]
      positivity
    · by_cases h' : j < t
      · simp [row, hj, h', show s ≤ j by omega]
        nlinarith [sq_nonneg (z j)]
      · simp [row, hj, h']
        positivity
  rw [← Finset.mul_sum, span_indicator hst ht, Finset.sum_add_distrib] at hsum
  unfold energy at hs hu
  linarith

theorem midpoint_energy {m s t u : ℕ} (hs : s ≤ u) (hu : u ≤ t) (ht : t ≤ m) :
    energy m (row m u) (fun j => (row m s j + row m t j)/2) = ((t-s : ℕ) : ℝ) := by
  unfold energy
  rw [← span_indicator (hs.trans hu) ht]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hjs : j < s
  · norm_num [row, hjs, show j < t by omega, show j < u by omega, show ¬s ≤ j by omega]
  · by_cases hjt : j < t
    · by_cases hju : j < u <;> norm_num [row, hjs, hjt, hju, show s ≤ j by omega]
    · norm_num [row, hjs, hjt, show ¬j < u by omega]

theorem chainCover_iff {m k : ℕ} {r : ℝ} :
    chainCover m k r ↔ m+1 ≤ k * (⌊(m : ℝ)*r^2⌋₊+1) := by
  classical
  let q : ℕ := ⌊(m : ℝ)*r^2⌋₊+1
  have hq : 0 < q := Nat.succ_pos _
  change chainCover m k r ↔ m+1 ≤ k*q
  constructor
  · rintro ⟨z,hz⟩
    choose a ha using hz
    let f : Fin (m+1) → Fin k × Fin q := fun i =>
      (a i, ⟨i.val % q, Nat.mod_lt _ hq⟩)
    have hcompare (i j : Fin (m+1)) (hij : (i:ℕ) ≤ j)
        (h : f i = f j) : (i:ℕ) = j := by
      have ha' : a i = a j := congrArg Prod.fst h
      have hmod : (i:ℕ) % q = (j:ℕ) % q := congrArg (fun x => (x.2 : ℕ)) h
      have hspan := cover_span (z (a i)) hij (Nat.le_of_lt_succ j.isLt) (ha i)
        (by simpa only [ha'] using ha j)
      have hspan' : (j:ℕ) - i < q := Nat.lt_succ_of_le hspan
      have hi := Nat.mod_add_div (i:ℕ) q
      have hj := Nat.mod_add_div (j:ℕ) q
      have hd₁ : (i:ℕ)/q ≤ (j:ℕ)/q := Nat.div_le_div_right hij
      by_contra hne
      have hneqdiv : (i:ℕ)/q ≠ (j:ℕ)/q := by
        intro heq
        apply hne
        rw [hmod, heq] at hi
        exact hi.symm.trans hj
      have hd₂ : (i:ℕ)/q + 1 ≤ (j:ℕ)/q := by omega
      have hmul := Nat.mul_le_mul_left q hd₂
      rw [Nat.mul_succ] at hmul
      omega
    have hinj : Function.Injective f := by
      intro i j h
      apply Fin.ext
      obtain hij | hji := le_total (i:ℕ) j
      · exact hcompare i j hij h
      · exact (hcompare j i hji h.symm).symm
    simpa using Fintype.card_le_of_injective f hinj
  · intro hk
    let lo (a : Fin k) : ℕ := a.val*q
    let hi (a : Fin k) : ℕ := min m (lo a+(q-1))
    refine ⟨fun a j => (row m (lo a) j + row m (hi a) j)/2, ?_⟩
    intro t
    have ht : (t:ℕ) < m+1 := t.isLt
    let a : Fin k := ⟨(t:ℕ)/q, (Nat.div_lt_iff_lt_mul hq).2 (by
      omega)⟩
    have hdiv := Nat.mod_add_div (t:ℕ) q
    have hmod := Nat.mod_lt (t:ℕ) hq
    have hlo : lo a = q*((t:ℕ)/q) := Nat.mul_comm _ _
    have hl : lo a ≤ (t:ℕ) := by omega
    have hu : (t:ℕ) ≤ hi a := by
      apply le_min <;> omega
    refine ⟨a, ?_⟩
    rw [midpoint_energy hl hu (min_le_left _ _)]
    have hd : hi a - lo a ≤ q-1 := by
      have hle : hi a ≤ lo a+(q-1) := min_le_right _ _
      exact Nat.sub_le_iff_le_add.mpr (by simpa [Nat.add_comm] using hle)
    have hnonneg : (0:ℝ) ≤ (m:ℝ)*r^2 := by positivity
    apply (Nat.le_floor_iff hnonneg).1
    simpa [q] using hd


theorem chainCover_exact {m k : ℕ} {r : ℝ} :
    chainCover m k r ↔
      ⌈((m+1 : ℕ) : ℝ) / ((⌊(m:ℝ)*r^2⌋₊ + 1 : ℕ) : ℝ)⌉₊ ≤ k := by
  rw [chainCover_iff, Nat.ceil_le]
  have hp : (0:ℝ) < ((⌊(m:ℝ)*r^2⌋₊ + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hp]
  norm_cast

theorem leastChainCover_exact (m : ℕ) (r : ℝ) :
    IsLeast {k : ℕ | chainCover m k r}
      ⌈((m+1 : ℕ) : ℝ) / ((⌊(m:ℝ)*r^2⌋₊ + 1 : ℕ) : ℝ)⌉₊ := by
  constructor
  · exact chainCover_exact.mpr le_rfl
  · intro k hk
    exact chainCover_exact.mp hk

#print axioms cover_span
#print axioms midpoint_energy
#print axioms chainCover_iff
#print axioms leastChainCover_exact

theorem covers_chain_iff {m k : ℕ} {r : ℝ} :
    Covers (chain m) r k false ↔ chainCover m k r := by
  classical
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨fun a j => if h : j < m then z a ⟨j,h⟩ else 0, ?_⟩
    intro t
    obtain ⟨a,ha⟩ := hz (finRow m t) ⟨t,rfl⟩
    refine ⟨a, ?_⟩
    rw [energy, ← Fin.sum_univ_eq_sum_range]
    simpa [row,finRow,sqEuclidean] using ha
  · rintro ⟨z,hz⟩
    refine ⟨fun a j => z a j, ?_⟩
    rintro _ ⟨t,rfl⟩
    obtain ⟨a,ha⟩ := hz t
    refine ⟨a, ?_⟩
    rw [energy, ← Fin.sum_univ_eq_sum_range] at ha
    exact ha

theorem closedCovers_least_chain (m : ℕ) (r : ℝ) :
    IsLeast {k : ℕ | Covers (chain m) r k false}
      ⌈((m+1 : ℕ) : ℝ) / ((⌊(m:ℝ)*r^2⌋₊ + 1 : ℕ) : ℝ)⌉₊ := by
  constructor
  · exact covers_chain_iff.mpr (leastChainCover_exact m r).1
  · intro k hk
    exact (leastChainCover_exact m r).2 (covers_chain_iff.mp hk)

#print axioms closedCovers_least_chain

theorem switching_energy {m s t : ℕ} (hst : s ≤ t) (ht : t ≤ m) :
    energy m (row m s) (row m t) = 4*((t-s:ℕ):ℝ) := by
  unfold energy
  rw [← span_indicator hst ht, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hjs : j < s
  · norm_num [row, hjs, show j<t by omega, show ¬s≤j by omega]
  · by_cases hjt : j<t <;> norm_num [row, hjs, hjt, show s≤j by omega]

theorem inverse_radius_chain {k : ℕ} (hk : 0 < k) :
    IsLeast {j : ℕ | Covers (chain (k^2)) (1/(k:ℝ)) j false}
      ⌈((k^2+1 : ℕ) : ℝ) / 2⌉₊ := by
  have hkn : (k:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have h : (((k^2:ℕ):ℝ)*(1/(k:ℝ))^2) = 1 := by
    push_cast
    field_simp
  have hresult := closedCovers_least_chain (k^2) (1/(k:ℝ))
  rw [h] at hresult
  norm_num at hresult ⊢
  exact hresult

#print axioms switching_energy
#print axioms inverse_radius_chain
end CriticalEntropy
