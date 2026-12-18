import AbsolutePaper.HardPAC

open scoped BigOperators
open MeasureTheory
namespace AbsolutePAC.Lower

noncomputable local instance lowerInterfaceDecEq {I : Type*} : DecidableEq I := Classical.decEq I

def FamilyShatters {I T : Type*} (F : Set (I → ℝ)) (γ : ℝ) (x : T → I) : Prop :=
  ∃ r : T → ℝ, ∀ σ : T → Bool, ∃ h ∈ F, ∀ i, γ/2 ≤ sign (σ i)*(h (x i)-r i)

def ExactFiniteFatDimension {I : Type*} (F : Set (I → ℝ)) (γ : ℝ) (d : ℕ) : Prop :=
  (∀ m : ℕ, ∀ x : Fin m → I, FamilyShatters F γ x → m ≤ d) ∧
    ∃ x : Fin d → I, FamilyShatters F γ x

def HardFamily (J K : Type*) (b w : ℝ) : Set (J × K → ℝ) :=
  Set.range (fun p : (J → Bool) × (J × K → Bool) => hardValue b w p.1 p.2)

theorem hardFamily_finite {J K : Type*} [Fintype J] [Fintype K] {b w : ℝ} :
    (HardFamily J K b w).Finite := Set.finite_range _

theorem hardFamily_bounded {J K : Type*} {b w R : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hR : b+w=R) {f : J × K → ℝ} (hf : f ∈ HardFamily J K b w) :
    ∀ i, f i ∈ Set.Icc (-R) R := by
  obtain ⟨⟨θ,s⟩,rfl⟩ := hf
  intro i
  simp only [hardValue]
  cases hθ : θ i.1 <;> cases hs : s i <;> simp [hθ,hs,sign] <;> constructor <;> linarith

theorem hardFamily_exact {d m : ℕ} (hm : 0 < m) {b w R γ : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hR : b+w=R) (ha : w < γ/2) (hγ : γ/2 ≤ R) :
    ExactFiniteFatDimension (HardFamily (Fin d) (Fin m) b w) γ d := by
  constructor
  · intro k x
    rintro ⟨r,hr⟩
    have H : HardShatters b w (γ/2) x := by
      refine ⟨r,fun σ => ?_⟩
      obtain ⟨_,⟨⟨θ,s⟩,rfl⟩,h⟩ := hr σ
      exact ⟨θ,s,h⟩
    simpa using hardShatters_card_upper x hb hw ha H
  · obtain ⟨r,hr⟩ := hardShatters_lower (J := Fin d) (b:=b) (w:=w)
      (⟨0,hm⟩ : Fin m) (by linarith : γ/2 ≤ b+w)
    refine ⟨fun j => (j,⟨0,hm⟩), r, fun σ => ?_⟩
    obtain ⟨θ,s,h⟩ := hr σ
    exact ⟨hardValue b w θ s,⟨(θ,s),rfl⟩,h⟩

noncomputable def GoodAgainst {I : Type*} [Fintype I] (F : Set (I → ℝ))
    (R a ε : ℝ) (h : I → ℝ) (s : I → Bool) : Bool := by
  classical exact decide (∀ f ∈ F, uniformAbsRisk R s h ≤ uniformAbsRisk R s f+a+ε)

theorem GoodAgainst_hard {J K : Type*} [Fintype J] [Fintype K] {b w R a ε : ℝ}
    (h : J × K → ℝ) (s : J × K → Bool) :
    GoodAgainst (HardFamily J K b w) R a ε h s = true ↔ HardGood R b w a ε h s := by
  classical
  unfold GoodAgainst HardGood
  rw [decide_eq_true_eq]
  constructor
  · exact fun h θ t => h _ ⟨(θ,t),rfl⟩
  · rintro h _ ⟨⟨θ,t⟩,rfl⟩
    exact h θ t

def HasUniformDeterministicPAC {I : Type} [Fintype I] [Nonempty I]
    (F : Set (I → ℝ)) (n : ℕ) (R a ε δ : ℝ) : Prop :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω) (μ : @Measure Ω m) (_ : @IsProbabilityMeasure Ω m μ)
    (L : Ω → SampleData I n → I → ℝ),
    (∀ x s, @MeasurableSet Ω m {ω | GoodAgainst F R a ε (L ω x) s = true}) ∧
      ∀ s : I → Bool, 1-δ ≤ (uniformWeights (Fin n → I)).expect (fun x =>
        μ.real {ω | GoodAgainst F R a ε (L ω (labelSample s x)) s = true})


end AbsolutePAC.Lower
