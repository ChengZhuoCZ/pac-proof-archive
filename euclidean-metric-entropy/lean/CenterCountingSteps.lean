import CenterWitnessPotential
import SauerPatterns

-- Source: CenterSauer

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

theorem shattered_thresholds_legal {Row : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (hB : ∀ r i, x r i ≤ B)
    {T : Finset (Fin m × ℕ)} (hT : StrictShatters (Set.range x) T) :
    ∀ j ∈ T, 0 < j.2 ∧ j.2 < B := by
  intro j hj
  obtain ⟨_,⟨r,rfl⟩,hr⟩ := hT (fun _ => false)
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := hT (fun _ => true)
  have hl : x r j.1 < j.2 := hr j hj
  have hu : j.2 < x s j.1 := hs j hj
  exact ⟨(Nat.zero_le _).trans_lt hl, hu.trans_le (hB s j.1)⟩

theorem witnessed_pattern_realized {Row I : Type*} [Fintype Row] {m B : ℕ}
    {x : Row → Fin m → ℕ} {P : I → FiniteLaw Row} {H : Finset I}
    {E : I → Finset Row} {U S : Finset (Test m B)} {k : ℕ}
    {b : Test m B → Bool} (hb : b ∈ witnessSet x P H E U S k) :
    ∃ r ∈ patternEvent x S b, True := by
  classical
  simp only [witnessSet, Finset.mem_filter, Finset.mem_univ, true_and] at hb
  obtain ⟨_,_,h,_,hm⟩ := hb
  have hpos : 0 < weightMass (P h) (E h ∩ patternEvent x S b) :=
    (show 0 < ((8 : ℝ)^(k+S.card))⁻¹ by positivity).trans_le hm
  by_contra hh
  have ht : patternEvent x S b = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr
    (fun r hr => hh ⟨r,hr,trivial⟩)
  simp [ht, weightMass] at hpos

/-- Every witnessed pattern induces a distinct realized strict pattern on
the same testing set; no shattering occurs through equality-to-threshold. -/
theorem witnessed_card_le_sauer
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) (H : Finset I)
    (E : I → Finset Row) (U S : Finset (Test m B)) (k d : ℕ)
    (hB : ∀ r i, x r i ≤ B)
    (hd : ∀ T : Finset (Fin m × ℕ), (∀ j ∈ T, 0 < j.2 ∧ j.2 < B) →
      StrictShatters (Set.range x) T → T.card ≤ d) :
    (witnessSet x P H E U S k).card ≤ ∑ j ∈ Finset.Iic d, S.card.choose j := by
  classical
  let seq (j : S) : Option (Fin m × ℕ) := some (j.val.1, j.val.2.val.val)
  let bits (b : Test m B → Bool) : Finset S := Finset.univ.filter (fun j => b j.val = true)
  let F := witnessSet x P H E U S k
  have hInj : Set.InjOn bits (F : Set (Test m B → Bool)) := by
    intro a ha b hb heq
    have ca : CanonicalPattern S a := by
      change a ∈ witnessSet x P H E U S k at ha
      simp only [witnessSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact ha.2.1
    have cb : CanonicalPattern S b := by
      change b ∈ witnessSet x P H E U S k at hb
      simp only [witnessSet, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact hb.2.1
    funext j
    by_cases hj : j ∈ S
    · have hm : a j = true ↔ b j = true := by
        have he : ((⟨j,hj⟩ : S) ∈ bits a) ↔ ((⟨j,hj⟩ : S) ∈ bits b) := by rw [heq]
        simpa [bits] using he
      cases ea : a j <;> cases eb : b j <;> simp [ea, eb] at hm ⊢
    · exact (ca j hj).trans (cb j hj).symm
  have hsub : F.image bits ⊆ patterns (Set.range x) seq := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨r,hr,_⟩ := witnessed_pattern_realized ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x r, ⟨r,rfl⟩,?_⟩
    intro j
    have hsign : decide (j ∈ bits a) = a j.val := by
      cases he : a j.val <;> simp [bits,he]
    rw [hsign]
    have hR := (mem_patternEvent x S a r).mp hr j.val j.property
    exact hR
  have hs := realized_patterns_sauer (Set.range x) seq d
    (fun T hT => hd T (shattered_thresholds_legal x hB hT) hT)
  rw [Fintype.card_coe S] at hs
  rw [← Finset.card_image_of_injOn hInj]
  exact (Finset.card_le_card hsub).trans hs

end CenterCount
#print axioms CenterCount.shattered_thresholds_legal
#print axioms CenterCount.witnessed_pattern_realized
#print axioms CenterCount.witnessed_card_le_sauer

-- Source: CenterPointwise

namespace CenterCount

/-- Unbalanced split inequality: a bad event costs a linear loss,
not a factor proportional to the exponent. -/
theorem asymmetric_pointwise (q : ℕ) {u y z v L : ℝ}
    (hu : 0 ≤ u) (hy : 0 ≤ y) (hz : 0 ≤ z) (hv : 0 ≤ v) (hL : 0 ≤ L)
    (hyu : y ≤ u) (hzu : z ≤ u) (hext : z + u - L ≤ v) :
    y ^ (q + 1) + z ^ (q + 1) ≤
      u ^ (q + 1) + (v / (3/2)) ^ (q + 1) + 2 * u ^ q * L := by
  have H := pow_le_pow_left₀ hy hyu (q + 1)
  have H' := pow_le_pow_left₀ hz hzu (q + 1)
  have Z : 0 ≤ (v / (3/2)) ^ (q + 1) := by positivity
  by_cases h : L ≤ u / 2
  · have hh : z ≤ v / (3/2) := by linarith
    have G := pow_le_pow_left₀ hz hh (q + 1)
    nlinarith [mul_nonneg (pow_nonneg hu q) hL]
  · have G : u ^ (q + 1) ≤ 2 * u ^ q * L := by
      rw [pow_succ]
      calc
        u ^ q * u ≤ u ^ q * (2 * L) := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hu q)
        _ = 2 * u ^ q * L := by ring
    linarith

theorem witness_deficit (q : ℕ) {u u' : ℝ} (hu' : 0 ≤ u') (hle : u' ≤ u) :
    u ^ q * (u - u') ≤ u ^ (q+1) - u' ^ (q+1) := by
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu' hle q) hu'
  rw [pow_succ, pow_succ, mul_sub]
  linarith

theorem balanced_pointwise (q : ℕ) {u y z v : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hyu : y ≤ u) (hzu : z ≤ u)
    (hext : y + z ≤ v) :
    y ^ q + z ^ q ≤ u ^ q + (v / (3/2)) ^ q := by
  rcases le_total y z with h | h
  · have H := pow_le_pow_left₀ hz hzu q
    have G := pow_le_pow_left₀ hy (show y ≤ v / (3/2) by linarith) q
    linarith
  · have H := pow_le_pow_left₀ hy hyu q
    have G := pow_le_pow_left₀ hz (show z ≤ v / (3/2) by linarith) q
    linarith

end CenterCount
#print axioms CenterCount.asymmetric_pointwise
#print axioms CenterCount.witness_deficit
#print axioms CenterCount.balanced_pointwise

-- Source: CenterNoQLoss

namespace CenterCount

/-- Normalized unbalanced loss estimate. The exponent changes the moment
in the potential but does not multiply either defect coefficient. -/
theorem normalized_expected_loss (q : ℕ) {u u' E D ε : ℝ}
    (hu' : 0 ≤ u') (hle : u' ≤ u) (hD : 0 < D)
    (hE : E ≤ (u - u') + u * ε) :
    2 * u^q * E / D^(q+1) ≤
      2 * ((u/D)^(q+1) - (u'/D)^(q+1)) + 2 * ε * (u/D)^(q+1) := by
  have hu := hu'.trans hle
  have h := mul_le_mul_of_nonneg_left hE (show 0 ≤ 2 * u ^ q by positivity)
  have h' := witness_deficit q hu' hle
  have h'' : 2 * u^q * E ≤ 2 * (u^(q+1) - u'^(q+1)) + 2 * ε * u^(q+1) := by
    rw [pow_succ] at *
    nlinarith [h, h']
  rw [div_pow, div_pow, ← sub_div, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h'' (pow_nonneg hD.le _)

end CenterCount
#print axioms CenterCount.normalized_expected_loss

-- Source: CenterPairSum

open scoped BigOperators
namespace CenterCount

/-- Bundling the no-new-test and one-new-test contributions does not
double-count any term in the parent potential. -/
theorem pairing_le_potential {A : Type*} [DecidableEq A] (j : A)
    (L U : Finset (Finset A)) (f : Finset A → ℝ)
    (hn : ∀ S, 0 ≤ f S)
    (hno : ∀ S ∈ L, j ∉ S)
    (hL : L ⊆ U) (hJ : ∀ S ∈ L, insert j S ∈ U) :
    (∑ S ∈ L, (f S + f (insert j S))) ≤ ∑ S ∈ U, f S := by
  classical
  let R := L.image (insert j)
  have hR : R ⊆ U := by
    intro S hS
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    exact hJ T hT
  have hdis : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro S hLS hRS
    obtain ⟨T, hT, hEq⟩ := Finset.mem_image.mp hRS
    exact hno S hLS (hEq ▸ Finset.mem_insert_self j T)
  have hi : Set.InjOn (insert j) (L : Set (Finset A)) := by
    intro S hS T hT h
    have h₁ : (insert j S).erase j = S := Finset.erase_insert (hno S hS)
    have h₂ : (insert j T).erase j = T := Finset.erase_insert (hno T hT)
    rw [← h₁, ← h₂, h]
  rw [Finset.sum_add_distrib, ← Finset.sum_image hi]
  change (∑ S ∈ L, f S) + (∑ S ∈ R, f S) ≤ _
  rw [← Finset.sum_union hdis]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hL hR) (fun S _ _ => hn S)

theorem low_potentials_le_parent_add_loss {A : Type*} [DecidableEq A] (j : A)
    (L U : Finset (Finset A)) (f y z loss : Finset A → ℝ)
    (hn : ∀ S, 0 ≤ f S)
    (hno : ∀ S ∈ L, j ∉ S)
    (hL : L ⊆ U) (hJ : ∀ S ∈ L, insert j S ∈ U)
    (hpoint : ∀ S ∈ L, y S + z S ≤ f S + f (insert j S) + loss S) :
    (∑ S ∈ L, y S) + (∑ S ∈ L, z S) ≤
      (∑ S ∈ U, f S) + ∑ S ∈ L, loss S := by
  rw [← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum hpoint).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add_right (pairing_le_potential j L U f hn hno hL hJ) _

end CenterCount
#print axioms CenterCount.pairing_le_potential

#print axioms CenterCount.low_potentials_le_parent_add_loss

-- Source: CenterSplitSums

open scoped BigOperators
namespace CenterCount

theorem balanced_normalized (q : ℕ) {u y z v D : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hyu : y ≤ u) (hzu : z ≤ u)
    (hext : y + z ≤ v) (hD : 0 < D) :
    (y/D)^q + (z/D)^q ≤ (u/D)^q + (v/((3/2)*D))^q := by
  have h := balanced_pointwise q hy hz hyu hzu hext
  have h' := div_le_div_of_nonneg_right h (pow_nonneg hD.le q)
  rw [add_div, add_div, ← div_pow, ← div_pow, ← div_pow, ← div_pow, div_div] at h'
  exact h'

/-- Bounds the split potential by its parent plus low-level losses and twice
the high-level truncation tail. This is used before expectation in the
asymmetric case, with zero loss in the balanced case. -/
theorem split_total_bound {A : Type*} [DecidableEq A] (j : A)
    (L T U : Finset (Finset A)) (f y z loss : Finset A → ℝ)
    (hdis : Disjoint L T)
    (hn : ∀ S, 0 ≤ f S)
    (hno : ∀ S ∈ L, j ∉ S)
    (hL : L ⊆ U) (hJ : ∀ S ∈ L, insert j S ∈ U)
    (hlow : ∀ S ∈ L, y S + z S ≤ f S + f (insert j S) + loss S)
    (htail : ∀ S ∈ T, y S + z S ≤ 2 * f S) :
    (∑ S ∈ L ∪ T, y S) + (∑ S ∈ L ∪ T, z S) ≤
      (∑ S ∈ U, f S) + (∑ S ∈ L, loss S) + 2 * ∑ S ∈ T, f S := by
  rw [← Finset.sum_add_distrib, Finset.sum_union hdis, Finset.sum_add_distrib]
  refine add_le_add (low_potentials_le_parent_add_loss j L U f y z loss hn hno hL hJ hlow) ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum htail

end CenterCount
#print axioms CenterCount.balanced_normalized
#print axioms CenterCount.split_total_bound

-- Source: CenterCore

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

theorem expectation_swap {A B : Type*} [Fintype A] [Fintype B]
    (P : FiniteLaw A) (Q : FiniteLaw B) (f : A → B → ℝ) :
    P.E (fun a => Q.E (f a)) = Q.E (fun b => P.E (fun a => f a b)) := by
  unfold FiniteLaw.E
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b _ =>
    Finset.sum_congr rfl (fun a _ => by ring))

/-- Core construction by Fubini and Markov. In the application f marks
exclusion from the large branch and b = √t. -/
theorem deterministic_core_mass {A B : Type*} [Fintype A] [Fintype B]
    (P : FiniteLaw A) (Q : FiniteLaw B) (f : A → B → ℝ)
    (a b : ℝ) (hb : 0 < b) (hn : ∀ i j, 0 ≤ f i j)
    (h : ∀ j, P.E (fun i => f i j) ≤ a) :
    1-a/b ≤ weightMass P (Finset.univ.filter (fun i => Q.E (f i) ≤ b) : Finset A) := by
  classical
  let g := fun i => Q.E (f i)
  have hg : ∀ i, 0 ≤ g i := fun i => Q.E_nonneg (hn i)
  let bad : Finset A := Finset.univ.filter (fun i => b < g i)
  let good : Finset A := Finset.univ.filter (fun i => g i ≤ b)
  have hmean : P.E g ≤ a := by
    dsimp [g]
    rw [expectation_swap, ← Q.E_const a]
    exact Q.E_mono h
  have hbad : weightMass P bad ≤ a/b := by
    apply (le_div_iff₀ hb).mpr
    rw [mul_comm, ← show P.E (fun i => if b < g i then b else 0) = b * weightMass P bad by
      unfold weightMass FiniteLaw.E bad
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hw : b < g i <;> simp [hw, mul_comm]]
    exact (P.E_mono (fun i => by split <;> linarith [hg i])).trans hmean
  have hpart : weightMass P bad + weightMass P good = 1 := by
    unfold weightMass bad good
    simp only [← not_lt]
    rw [Finset.sum_filter_add_sum_filter_not]
    exact P.w_sum
  change 1-a/b ≤ weightMass P good
  linarith

end CenterCount
#print axioms CenterCount.expectation_swap
#print axioms CenterCount.deterministic_core_mass

namespace CenterCount
open CriticalEntropy

theorem core_card_of_uniform {A B : Type*} [Fintype A] [Fintype B]
    (P : FiniteLaw A) (Q : FiniteLaw B) (f : A → B → ℝ)
    (hnA : 0 < Fintype.card A)
    (hP : ∀ i, P.w i = (Fintype.card A : ℝ)⁻¹)
    (a b : ℝ) (hb : 0 < b) (hn : ∀ i j, 0 ≤ f i j)
    (h : ∀ j, P.E (fun i => f i j) ≤ a) :
    (1-a/b) * (Fintype.card A : ℝ) ≤
      ((Finset.univ.filter (fun i => Q.E (f i) ≤ b)).card : ℝ) := by
  classical
  have hc := deterministic_core_mass P Q f a b hb hn h
  unfold weightMass at hc
  simp only [hP, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv] at hc
  have hd : (0 : ℝ) < Fintype.card A := by exact_mod_cast hnA
  exact (le_div_iff₀ hd).mp hc

end CenterCount
#print axioms CenterCount.core_card_of_uniform

-- Source: CenterBalancedStep

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

noncomputable def potentialTerm {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) (H : Finset I)
    (E : I → Finset Row) (U S : Finset (Test m B)) (k q : ℕ) : ℝ :=
    (((witnessSet x P H E U S k).card : ℝ) / (3/2)^S.card)^q

theorem balanced_actual_pointwise
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row)
    {H H₀ H₁ : Finset I} {E E₀ E₁ : I → Finset Row}
    {U U₀ U₁ S : Finset (Test m B)} (k q : ℕ)
    (hH₀ : H₀ ⊆ H) (hH₁ : H₁ ⊆ H) (hU₀ : U₀ ⊆ U) (hU₁ : U₁ ⊆ U)
    (he₀ : ∀ h ∈ H₀, E₀ h ⊆ E h) (he₁ : ∀ h ∈ H₁, E₁ h ⊆ E h)
    {j : Test m B} (hj : j ∈ U) (hjS : j ∉ S)
    (hsgn₀ : ∀ h ∈ H₀, ∀ r ∈ E₀ h, strictTest x j false r)
    (hsgn₁ : ∀ h ∈ H₁, ∀ r ∈ E₁ h, strictTest x j true r) :
    potentialTerm x P H₀ E₀ U₀ S k q + potentialTerm x P H₁ E₁ U₁ S k q ≤
      potentialTerm x P H E U S k q + potentialTerm x P H E U (insert j S) k q := by
  unfold potentialTerm
  have ha : ((witnessSet x P H₀ E₀ U₀ S k).card : ℝ) ≤ (witnessSet x P H E U S k).card := by
    exact_mod_cast witness_subfamily_count x P k hH₀ hU₀ he₀
  have hb : ((witnessSet x P H₁ E₁ U₁ S k).card : ℝ) ≤ (witnessSet x P H E U S k).card := by
    exact_mod_cast witness_subfamily_count x P k hH₁ hU₁ he₁
  have hc : ((witnessSet x P H₀ E₀ U₀ S k).card : ℝ) +
      (witnessSet x P H₁ E₁ U₁ S k).card ≤ (witnessSet x P H E U (insert j S) k).card := by
    exact_mod_cast balanced_witness_count x P k hH₀ hH₁ hU₀ hU₁ he₀ he₁ hj hjS hsgn₀ hsgn₁
  rw [Finset.card_insert_of_not_mem hjS, pow_succ, mul_comm ((3/2 : ℝ)^S.card)]
  exact balanced_normalized q (by positivity) (by positivity) ha hb hc (by positivity)

end CenterCount
#print axioms CenterCount.balanced_actual_pointwise

-- Source: CenterAsymmetricStep

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

theorem asymmetric_normalized (q : ℕ) {u y z v D L : ℝ}
    (hu : 0 ≤ u) (hy : 0 ≤ y) (hz : 0 ≤ z) (hv : 0 ≤ v)
    (hL : 0 ≤ L) (hyu : y ≤ u) (hzu : z ≤ u) (hext : z+u-L ≤ v) (hD : 0 < D) :
    (y/D)^(q+1) + (z/D)^(q+1) ≤ (u/D)^(q+1) + (v/((3/2)*D))^(q+1) +
      (2*u^q*L)/D^(q+1) := by
  have h := asymmetric_pointwise q hu hy hz hv hL hyu hzu hext
  have h' := div_le_div_of_nonneg_right h (pow_nonneg hD.le (q+1))
  rw [add_div, add_div, add_div, ← div_pow, ← div_pow, ← div_pow, ← div_pow, div_div] at h'
  exact h'

/-- Original small child adjoins the splitting sign; the large child
keeps its event untouched. Parent patterns whose large-sign extension
was certified constitute G. -/
theorem asymmetric_actual_pointwise
    {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row)
    {H H₁ H₂ : Finset I} {E E₁ : I → Finset Row}
    {U U₁ U₂ S : Finset (Test m B)} (k q : ℕ)
    (hH₁ : H₁ ⊆ H) (hH₂ : H₂ ⊆ H) (hU₁ : U₁ ⊆ U) (hU₂ : U₂ ⊆ U)
    (he₁ : ∀ h ∈ H₁, E₁ h ⊆ E h)
    {j : Test m B} (hj : j ∈ U) (hjS : j ∉ S) {s : Bool}
    (hsgn₁ : ∀ h ∈ H₁, ∀ r ∈ E₁ h, strictTest x j s r)
    (G : Finset (Test m B → Bool)) (hG : G ⊆ witnessSet x P H E U S k)
    (hgood : ∀ b ∈ G, setSign j (!s) b ∈ witnessSet x P H E U (insert j S) k) :
    let u : ℝ := (witnessSet x P H E U S k).card
    let L : ℝ := u - (G.card : ℝ)
    potentialTerm x P H₂ E U₂ S k (q+1) + potentialTerm x P H₁ E₁ U₁ S k (q+1) ≤
      potentialTerm x P H E U S k (q+1) + potentialTerm x P H E U (insert j S) k (q+1) +
      (2*u^q*L)/((3/2)^S.card)^(q+1) := by
  dsimp only
  unfold potentialTerm
  have ha : ((witnessSet x P H₂ E U₂ S k).card : ℝ) ≤ (witnessSet x P H E U S k).card := by
    exact_mod_cast witness_subfamily_count x P k hH₂ hU₂ (fun _ _ => Finset.Subset.rfl)
  have hb : ((witnessSet x P H₁ E₁ U₁ S k).card : ℝ) ≤ (witnessSet x P H E U S k).card := by
    exact_mod_cast witness_subfamily_count x P k hH₁ hU₁ he₁
  have hc : ((witnessSet x P H₁ E₁ U₁ S k).card : ℝ) +
      G.card ≤ (witnessSet x P H E U (insert j S) k).card := by
    exact_mod_cast asymmetric_witness_count x P k hH₁ hU₁ he₁ hj hjS hsgn₁ G hG hgood
  have hg : (G.card : ℝ) ≤ (witnessSet x P H E U S k).card := by exact_mod_cast Finset.card_le_card hG
  rw [Finset.card_insert_of_not_mem hjS, show ((3/2 : ℝ)^(S.card+1)) = (3/2)*((3/2 : ℝ)^S.card) by rw [pow_succ, mul_comm]]
  exact asymmetric_normalized q (by positivity) (by positivity) (by positivity)
    (by positivity) (sub_nonneg.mpr hg) ha hb (by linarith) (by positivity)

end CenterCount
#print axioms CenterCount.asymmetric_normalized
#print axioms CenterCount.asymmetric_actual_pointwise

-- Source: CenterHistory

namespace CenterCount

/-- Reverse-time list representation of a sequential history. The head is
the last sign disclosed. Each extension retains at least one eighth mass. -/
inductive ValidHistory {Test : Type*} (mass : List Test → ℝ) : List Test → Prop
  | empty : mass [] = 1 → ValidHistory mass []
  | step {past : List Test} {a : Test} :
      ValidHistory mass past → mass past / 8 ≤ mass (a :: past) →
      ValidHistory mass (a :: past)

theorem history_lower {Test : Type*} {m : List Test → ℝ} {past : List Test}
    (h : ValidHistory m past) : ((8 : ℝ) ^ past.length)⁻¹ ≤ m past := by
  induction h with
  | empty h => simp [h]
  | @step past a h ha ih =>
    rw [List.length_cons, pow_succ, mul_inv]
    calc
      _ = ((8 : ℝ) ^ past.length)⁻¹ / 8 := by rw [div_eq_mul_inv]
      _ ≤ m past / 8 := div_le_div_of_nonneg_right ih (by norm_num)
      _ ≤ _ := ha

theorem history_lower_budget {Test : Type*} {m : List Test → ℝ} {past : List Test}
    (h : ValidHistory m past) {k : ℕ} (hk : past.length ≤ k) :
    ((8 : ℝ) ^ k)⁻¹ ≤ m past := by
  refine le_trans ?_ (history_lower h)
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hk)

end CenterCount
#print axioms CenterCount.history_lower
#print axioms CenterCount.history_lower_budget

-- Source: CenterAdmissible

open scoped BigOperators
namespace CenterCount
open CriticalEntropy

noncomputable def varyingTests {I : Type*} {m B : ℕ}
    (c : I → Fin m → Fin B) (H : Finset I) : Finset (Test m B) := by
  classical
  exact Finset.univ.filter (fun j =>
    (∃ h ∈ H, (j.2.val.val : ℝ) < centerVal (c h) j.1) ∧
    (∃ h ∈ H, centerVal (c h) j.1 < (j.2.val.val : ℝ)))

theorem varyingTests_mono {I : Type*} {m B : ℕ}
    (c : I → Fin m → Fin B) {H H' : Finset I} (h : H' ⊆ H) :
    varyingTests c H' ⊆ varyingTests c H := by
  classical
  intro j hj
  simp only [varyingTests, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  obtain ⟨⟨a, ha, hj₁⟩, b, hb, hj₂⟩ := hj
  exact ⟨⟨a, h ha, hj₁⟩, b, h hb, hj₂⟩

theorem varyingTests_excluded_of_constant {I : Type*} {m B : ℕ}
    (c : I → Fin m → Fin B) (H : Finset I) (j : Test m B)
    (h : (∀ a ∈ H, (j.2.val.val : ℝ) ≤ centerVal (c a) j.1) ∨
      (∀ a ∈ H, centerVal (c a) j.1 ≤ (j.2.val.val : ℝ))) :
    j ∉ varyingTests c H := by
  classical
  intro hj
  simp only [varyingTests, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  obtain ⟨⟨a, ha, hj₁⟩, b, hb, hj₂⟩ := hj
  rcases h with h | h
  · exact (not_lt_of_ge (h b hb)) hj₂
  · exact (not_lt_of_ge (h a ha)) hj₁

noncomputable def historyEvent {Row : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (history : List (Test m B × Bool)) : Finset Row := by
  classical
  exact signedEvent x history.toFinset

/-- Exactly the paper's sequential sign-retention rule with a logarithmic
budget, before invoking the geometric split lemmas. -/
def IsAdmissible {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) (M : ℕ) (Ch : ℝ)
    (H : Finset I) (history : I → List (Test m B × Bool)) : Prop :=
  H.Nonempty ∧ ∀ i ∈ H,
    ((history i).length : ℝ) ≤ Ch * Real.log ((M : ℝ) / H.card) ∧
    ValidHistory (fun z => weightMass (P i) (historyEvent x z)) (history i)

theorem admissible_mass_floor {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) (M k : ℕ) {Ch : ℝ}
    {H : Finset I} {history : I → List (Test m B × Bool)}
    (h : IsAdmissible x P M Ch H history)
    (hk : Ch * Real.log ((M : ℝ) / H.card) ≤ (k : ℝ))
    {i : I} (hi : i ∈ H) :
    ((8 : ℝ)^k)⁻¹ ≤ weightMass (P i) (historyEvent x (history i)) := by
  exact history_lower_budget (h.2 i hi).2
    (by exact_mod_cast (h.2 i hi).1.trans hk)

theorem admissible_restrict {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) (M : ℕ) {Ch : ℝ}
    (hM : 0 < M) (hCh : 0 ≤ Ch)
    {H H' : Finset I} {history : I → List (Test m B × Bool)}
    (h : IsAdmissible x P M Ch H history) (hH' : H'.Nonempty) (hsub : H' ⊆ H) :
    IsAdmissible x P M Ch H' history := by
  have hHC : (0 : ℝ) < H.card := by exact_mod_cast Finset.card_pos.mpr h.1
  have hH'C : (0 : ℝ) < H'.card := by exact_mod_cast Finset.card_pos.mpr hH'
  have hcard : (H'.card : ℝ) ≤ H.card := by exact_mod_cast Finset.card_le_card hsub
  have hratio : (M : ℝ) / H.card ≤ (M : ℝ) / H'.card :=
    div_le_div_of_nonneg_left (by positivity) hH'C hcard
  have hlog := Real.log_le_log (show 0 < (M : ℝ) / H.card by positivity) hratio
  refine ⟨hH',fun i hi => ⟨?_,(h.2 i (hsub hi)).2⟩⟩
  exact (h.2 i (hsub hi)).1.trans (mul_le_mul_of_nonneg_left hlog hCh)

theorem admissible_extend {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) (M : ℕ) {Ch : ℝ}
    {H H' : Finset I} {history : I → List (Test m B × Bool)}
    (h : IsAdmissible x P M Ch H history) (hH' : H'.Nonempty) (hsub : H' ⊆ H)
    (hcost : Ch * Real.log ((M : ℝ) / H.card) + 1 ≤ Ch * Real.log ((M : ℝ) / H'.card))
    (a : Test m B × Bool)
    (hprob : ∀ i ∈ H', weightMass (P i) (historyEvent x (history i)) / 8 ≤
      weightMass (P i) (historyEvent x (a :: history i))) :
    IsAdmissible x P M Ch H' (fun i => a :: history i) := by
  refine ⟨hH',fun i hi => ⟨?_,ValidHistory.step (h.2 i (hsub hi)).2 (hprob i hi)⟩⟩
  simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
  exact (add_le_add_right (h.2 i (hsub hi)).1 1).trans hcost

theorem admissible_initial {Row I : Type*} [Fintype Row] {m B : ℕ}
    (x : Row → Fin m → ℕ) (P : I → FiniteLaw Row) (Ch : ℝ)
    (H : Finset I) (hH : H.Nonempty) :
    IsAdmissible (B := B) x P H.card Ch H (fun _ => []) := by
  classical
  have hC : (H.card : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Finset.card_pos.mpr hH)
  refine ⟨hH,fun i _ => ⟨?_,ValidHistory.empty ?_⟩⟩
  · simp [div_self hC]
  · simpa [historyEvent, signedEvent] using mass_full (P i)

end CenterCount
#print axioms CenterCount.varyingTests_mono
#print axioms CenterCount.varyingTests_excluded_of_constant
#print axioms CenterCount.admissible_mass_floor

#print axioms CenterCount.admissible_restrict
#print axioms CenterCount.admissible_extend

#print axioms CenterCount.admissible_initial
