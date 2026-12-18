import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

open scoped BigOperators
open MeasureTheory
namespace AbsolutePAC.Lower

noncomputable local instance finiteSeedDecEq {I : Type*} : DecidableEq I := Classical.decEq I

/-- On finite data and a finite list of scored truth laws, an arbitrary random seed
can be compressed exactly as far as all success-event probabilities are concerned. -/
theorem finite_seed_reduction {Ω D T V : Type*} [Fintype D] [Fintype T]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : Ω → D → V) (good : V → T → Bool)
    (hmeas : ∀ d t, MeasurableSet {ω | good (L ω d) t = true}) :
    ∃ (q : (D × T → Bool) → ℝ) (L' : (D × T → Bool) → D → V),
      (∀ p, 0 ≤ q p) ∧ (∑ p, q p = 1) ∧ ∀ d t,
      (∑ p, q p * (if good (L' p d) t then 1 else 0)) =
        μ.real {ω | good (L ω d) t = true} := by
  classical
  let P (ω : Ω) (x : D × T) := good (L ω x.1) x.2
  have hP : Measurable P := by
    apply measurable_pi_lambda
    intro x
    apply measurable_to_countable'
    intro b
    cases b
    · convert (hmeas x.1 x.2).compl using 1
      ext ω
      simp [P]
    · exact hmeas x.1 x.2
  let A (p : D × T → Bool) := P ⁻¹' {p}
  have hA (p) : MeasurableSet (A p) := hP (measurableSet_singleton _)
  have hdis : Pairwise (fun p q => Disjoint (A p) (A q)) := by
    intro p q hpq
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    exact hpq ((Set.mem_singleton_iff.mp h₁).symm.trans (Set.mem_singleton_iff.mp h₂))
  have hΩ : Nonempty Ω := by
    by_contra! h
    have : (Set.univ : Set Ω) = ∅ := Set.eq_empty_iff_forall_not_mem.mpr (fun ω _ => h ⟨ω⟩)
    have hh : μ Set.univ = 1 := measure_univ
    simp [this] at hh
  let ω₀ := Classical.choice hΩ
  let ωp (p : D × T → Bool) : Ω := if h : ∃ ω, P ω = p then h.choose else ω₀
  let q (p : D × T → Bool) := μ.real (A p)
  have nonneg (p) : 0 ≤ q p := ENNReal.toReal_nonneg
  have qzero (p) (h : ¬∃ ω, P ω = p) : q p = 0 := by
    have H : A p = ∅ := Set.eq_empty_iff_forall_not_mem.mpr (fun ω hω => h ⟨ω,Set.mem_singleton_iff.mp hω⟩)
    simp [q,H]
  have qsum (F : Finset (D × T → Bool)) :
      (∑ p ∈ F, q p) = μ.real (⋃ p ∈ F, A p) := by
    unfold q
    rw [measureReal_biUnion_finset (fun _ _ _ _ hpq => hdis hpq) (fun p _ => hA p)]
  refine ⟨q, fun p => L (ωp p), nonneg, ?_, ?_⟩
  · rw [qsum]
    have hU : (⋃ p ∈ (Finset.univ : Finset (D × T → Bool)), A p) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro ω
      exact Set.mem_iUnion.mpr ⟨P ω,Set.mem_iUnion.mpr ⟨Finset.mem_univ _,by simp [A]⟩⟩
    rw [hU]
    simp
  · intro d t
    have H (p : D × T → Bool) :
        q p*(if good (L (ωp p) d) t then 1 else 0) =
          q p*(if p (d,t) then 1 else 0) := by
      by_cases h : ∃ ω, P ω = p
      · have hh : P (ωp p) = p := by dsimp [ωp]; rw [dif_pos h]; exact h.choose_spec
        rw [show good (L (ωp p) d) t = p (d,t) from congrFun hh (d,t)]
      · rw [qzero p h, zero_mul, zero_mul]
    simp_rw [H, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, qsum]
    congr 1
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p,hp,hw⟩
      exact (congrFun (Set.mem_singleton_iff.mp hw : P ω = p) (d,t)).trans hp
    · intro h
      exact ⟨P ω,h,by simp [A]⟩

#print axioms finite_seed_reduction
end AbsolutePAC.Lower
