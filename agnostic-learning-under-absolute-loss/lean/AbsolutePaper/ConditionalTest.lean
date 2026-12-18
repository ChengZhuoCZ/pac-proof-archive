import AbsolutePaper.SampleDecomposition
import AbsolutePaper.SignTesting

open scoped BigOperators
namespace AbsolutePAC.Lower

noncomputable local instance conditionalTestDecEq {I : Type*} : DecidableEq I := Classical.decEq I

theorem signExpectation_ignore_missing {I : Type*} [Fintype I] (A : Finset I) (b : I → ℝ)
    (v : ({i // i ∈ A} → Bool) → ℝ) :
    signExpectation b (fun s => v (splitSigns A s).1) =
      signExpectation (fun i : {i // i ∈ A} => b i) v := by
  rw [signExpectation_split A]
  congr 1
  funext s
  simp only [Equiv.apply_symm_apply, signExpectation_const]

theorem repeatedSample_testing {I : Type*} [Fintype I] {n : ℕ} (x : Fin n → I)
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (v : (Fin n → Bool) → ℝ) (hv : ∀ s, |v s| ≤ 1) :
    (signExpectation (fun _ : I => β) (fun s => v (fun i => s (x i))) -
      signExpectation (fun _ : I => -β) (fun s => v (fun i => s (x i))))/2 ≤
      Real.sqrt (1-(1-β^2)^n) := by
  have hfun (s : I → Bool) : observedSign x (splitSigns (sampledPoints x) s).1 = fun i => s (x i) := rfl
  change (signExpectation (fun _ : I => β)
      (fun s => v (observedSign x (splitSigns (sampledPoints x) s).1)) -
    signExpectation (fun _ : I => -β)
      (fun s => v (observedSign x (splitSigns (sampledPoints x) s).1)))/2 ≤ _
  rw [signExpectation_ignore_missing (sampledPoints x) (fun _ : I => β) (fun s => v (observedSign x s)),
      signExpectation_ignore_missing (sampledPoints x) (fun _ : I => -β) (fun s => v (observedSign x s))]
  refine (opposite_sign_testing hβ hβ' (fun s => v (observedSign x s)) (fun s => hv _)).trans ?_
  apply Real.sqrt_le_sqrt
  have hcard : Fintype.card {i // i ∈ sampledPoints x} ≤ n := by
    simpa using sampledPoints_card x
  have hbb : 0 ≤ 1-β^2 := by nlinarith
  have hbb' : 1-β^2 ≤ 1 := by nlinarith [sq_nonneg β]
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hcard
  rw [congrArg (fun k : ℕ => (1-β^2)^k) hm]
  rw [pow_add]
  have hp : (1-β^2)^m ≤ 1 := pow_le_one₀ hbb hbb'
  have hh := mul_le_mul_of_nonneg_left hp (pow_nonneg hbb (Fintype.card {i // i ∈ sampledPoints x}))
  linarith

theorem group_conditioned_testing {I : Type*} [Fintype I] (A : Finset I)
    (b : I → ℝ) (hb : ∀ i, |b i| ≤ 1)
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (v : (I → Bool) → ℝ) (hv : ∀ s, |v s| ≤ 1) :
    (signExpectation (fun i => if i ∈ A then β else b i) v -
     signExpectation (fun i => if i ∈ A then -β else b i) v)/2 ≤
      β*Real.sqrt (A.card : ℝ) := by
  classical
  rw [signExpectation_split A, signExpectation_split A]
  have ho (c : ℝ) : (fun i : {i // i ∈ A} => if i.1 ∈ A then c else b i.1) = fun _ => c := by
    funext i
    exact if_pos i.2
  have hu (c : ℝ) : (fun i : {i // i ∉ A} => if i.1 ∈ A then c else b i.1) = fun i => b i.1 := by
    funext i
    exact if_neg i.2
  rw [ho β,ho (-β),hu β,hu (-β)]
  have hh (o : {i // i ∈ A} → Bool) : |signExpectation
      (fun i : {i // i ∉ A} => b i) (fun s => v ((splitSigns A).symm (o,s)))| ≤ 1 := by
    apply abs_le.mpr
    constructor
    · rw [← signExpectation_const (fun i : {i // i ∉ A} => b i) (-1)]
      exact signExpectation_mono (b := fun i : {i // i ∉ A} => b i) (fun i => hb i) (fun s => (abs_le.mp (hv _)).1)
    · rw [← signExpectation_const (fun i : {i // i ∉ A} => b i) 1]
      exact signExpectation_mono (b := fun i : {i // i ∉ A} => b i) (fun i => hb i) (fun s => (abs_le.mp (hv _)).2)
  have H := opposite_sign_testing hβ hβ' _ hh
  exact H.trans (by simpa using testing_power_le β hβ hβ' A.card)

#print axioms repeatedSample_testing
#print axioms group_conditioned_testing
end AbsolutePAC.Lower
