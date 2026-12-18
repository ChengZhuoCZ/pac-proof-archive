import AbsolutePaper.SignVariance
import Mathlib.Logic.Equiv.Prod

open scoped BigOperators
namespace AbsolutePAC.Lower

noncomputable local instance sampleDecompositionDecEq {I : Type*} : DecidableEq I := Classical.decEq I
noncomputable local instance lowerSubtypeFintype {I : Type*} [Fintype I] (p : I → Prop) [DecidablePred p] : Fintype (Subtype p) := Subtype.fintype p

noncomputable def sampledPoints {I : Type*} {n : ℕ} (x : Fin n → I) : Finset I := Finset.univ.image x

theorem sampledPoints_card {I : Type*} {n : ℕ} (x : Fin n → I) :
    (sampledPoints x).card ≤ n := by
  simpa [sampledPoints] using Finset.card_image_le (s := Finset.univ) (f := x)

noncomputable def observedSign {I : Type*} {n : ℕ} (x : Fin n → I)
    (s : {i // i ∈ sampledPoints x} → Bool) (i : Fin n) : Bool :=
  s ⟨x i, Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

theorem observedSign_repeats {I : Type*} {n : ℕ} (x : Fin n → I)
    (s : {i // i ∈ sampledPoints x} → Bool) {i j : Fin n} (h : x i = x j) :
    observedSign x s i = observedSign x s j := by
  unfold observedSign
  exact congrArg s (Subtype.ext h)

noncomputable def splitSigns {I : Type*} (A : Finset I) :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ A) (fun _ => Bool)

theorem signMass_split {I : Type*} [Fintype I] (A : Finset I)
    (b : I → ℝ) (s : I → Bool) : signMass b s =
      signMass (fun i : {i // i ∈ A} => b i) (splitSigns A s).1 *
      signMass (fun i : {i // i ∉ A} => b i) (splitSigns A s).2 := by
  unfold signMass
  convert (Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ A)
    (fun i => biasMass (b i) (s i))).symm using 2 <;> simp [splitSigns]
  congr 1
  ext i
  simp

theorem signExpectation_split {I : Type*} [Fintype I] (A : Finset I)
    (b : I → ℝ) (f : (I → Bool) → ℝ) :
    signExpectation b f =
      signExpectation (fun i : {i // i ∈ A} => b i) (fun s =>
        signExpectation (fun i : {i // i ∉ A} => b i)
          (fun u => f ((splitSigns A).symm (s,u)))) := by
  unfold signExpectation
  rw [← (splitSigns A).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr (by ext; simp) ?_
  intro s _
  rw [Finset.mul_sum]
  refine Finset.sum_congr (by ext; simp) ?_
  intro u _
  rw [signMass_split A, Equiv.apply_symm_apply, mul_assoc]

theorem absent_conditional_chebyshev {I : Type*} [Fintype I] (A : Finset I)
    {b : I → ℝ} (hb : ∀ i, |b i| ≤ 1)
    (c : ({i // i ∈ A} → Bool) → I → ℝ) {r V : ℝ} (hr : 0 < r)
    (hV : ∀ s, (∑ i : {i // i ∉ A}, (c s i)^2 * (1-(b i)^2)) ≤ V) :
    signProbability b
      (fun S => r ≤ |∑ i : {i // i ∉ A}, c (splitSigns A S).1 i * (sign (S i)-b i)|) ≤ V/r^2 := by
  rw [signProbability, signExpectation_split A, ← signExpectation_const (fun i : {i // i ∈ A} => b i) (V/r^2)]
  apply signExpectation_mono (b := fun i : {i // i ∈ A} => b i) (fun i => hb i)
  intro o
  have H := (signChebyshev (fun i : {i // i ∉ A} => hb i) (fun i => c o i) hr).trans
    (div_le_div_of_nonneg_right (hV o) (sq_nonneg r))
  convert H using 2
  unfold signProbability
  congr 1
  funext u
  have hsplit : splitSigns A ((splitSigns A).symm (o,u)) = (o,u) := (splitSigns A).apply_symm_apply _
  have hu (i : {i // i ∉ A}) : ((splitSigns A).symm (o,u)) i = u i :=
    congrFun (congrArg Prod.snd hsplit) i
  simp only [hsplit,hu]

#print axioms observedSign_repeats
#print axioms absent_conditional_chebyshev
end AbsolutePAC.Lower
