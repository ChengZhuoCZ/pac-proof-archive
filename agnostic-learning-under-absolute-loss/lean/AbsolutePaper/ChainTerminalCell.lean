import AbsolutePaper.ChainPartition
import AbsolutePaper.ChainAveraging
import AbsolutePaper.ChainState

namespace AbsolutePAC.Partial
open scoped BigOperators

variable {Ω : Type*}

theorem finite_three_piece (C : Finset Ω) (p : Ω → ℝ) (u : Ω → Option Bool) (s : Bool)
    (F : Ω → ℝ) (hp : ∀ ω ∈ C, 0 ≤ p ω) (c₁ c₂ c₃ : ℝ)
    (h₁ : ∀ ω ∈ C, u ω = some s → F ω ≤ c₁)
    (h₂ : ∀ ω ∈ C, u ω = some (!s) → F ω ≤ c₂)
    (h₃ : ∀ ω ∈ C, u ω = none → F ω ≤ c₃) :
    (∑ ω ∈ C, p ω*F ω) ≤
      c₁*(∑ ω ∈ C.filter (fun ω => u ω = some s),p ω) +
      c₂*(∑ ω ∈ C.filter (fun ω => u ω = some (!s)),p ω) +
      c₃*(∑ ω ∈ C.filter (fun ω => u ω = none),p ω) := by
  classical
  simp_rw [Finset.sum_filter,Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω hω
  have hex : u ω = none ∨ ∃ b, u ω = some b := by
    cases u ω with
    | none => exact Or.inl rfl
    | some b => exact Or.inr ⟨b,rfl⟩
  rcases hex with hu | ⟨b,hu⟩
  · simp [hu]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (h₃ ω hω hu) (hp ω hω)
  · cases s <;> cases b <;> simp [hu] <;>
      first
      | simpa [mul_comm] using mul_le_mul_of_nonneg_left (h₁ ω hω hu) (hp ω hω)
      | simpa [mul_comm] using mul_le_mul_of_nonneg_left (h₂ ω hω hu) (hp ω hω)

theorem piece_mass_total (C : Finset Ω) (p : Ω → ℝ) (u : Ω → Option Bool) (s : Bool) :
    (∑ x ∈ C.filter (fun x => u x = some s),p x) +
    (∑ x ∈ C.filter (fun x => u x = some (!s)),p x) +
    (∑ x ∈ C.filter (fun x => u x = none),p x) = ∑ x ∈ C,p x := by
  classical
  simp_rw [Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have he : u x = none ∨ ∃ b, u x = some b := by
    cases u x with
    | none => exact Or.inl rfl
    | some b => exact Or.inr ⟨b,rfl⟩
  rcases he with he | ⟨b,he⟩
  · simp [he]
  · cases s <;> cases b <;> simp [he]

noncomputable def signPiece (C : Finset Ω) (p : Ω → ℝ) (u : Ω → Option Bool) (s : Bool) : ℝ :=
  (∑ x ∈ C.filter (fun x => u x = some s),p x)/(∑ x ∈ C,p x)

theorem freeze_raw_error (C : Finset Ω) (p : Ω → ℝ) (u : Ω → Option Bool)
    (σ : Ω → Bool) (s : Bool) (hp : ∀ x ∈ C, 0 ≤ p x)
    (hm : 0 < ∑ x ∈ C,p x) (hr : signPiece C p u true + signPiece C p u false ≤ 1/4) :
    (∑ x ∈ C, p x * (score (σ x) (u x) -
      realSign (σ x)*freeze s (oppositeMass s (signPiece C p u true) (signPiece C p u false)))) ≤ 0 := by
  classical
  let T := ∑ x ∈ C, p x
  let a := ∑ x ∈ C.filter (fun x => u x = some s), p x
  let b := ∑ x ∈ C.filter (fun x => u x = some (!s)), p x
  let c := ∑ x ∈ C.filter (fun x => u x = none), p x
  let r := (a+b)/T
  let w := b/T
  have hw' : oppositeMass s (signPiece C p u true) (signPiece C p u false) = w := by
    cases s <;> rfl
  have h₁ : 0 ≤ w := div_nonneg (Finset.sum_nonneg fun x hx => hp x (Finset.mem_filter.mp hx).1) hm.le
  have ha : 0 ≤ a := Finset.sum_nonneg fun x hx => hp x (Finset.mem_filter.mp hx).1
  have hr' : r ≤ 1/4 := by
    dsimp [r,a,b,T]
    rw [add_div]
    cases s
    · simpa [signPiece, add_comm] using hr
    · exact hr
  have hwr : w ≤ r := div_le_div_of_nonneg_right (by linarith) hm.le
  rw [hw']
  have H := finite_three_piece C p u s (fun x =>
      score (σ x) (u x)-realSign (σ x)*freeze s w) hp (4*w) 2 (-4*w)
    (fun x _ h => by simp only [h]; exact freeze_pointwise_major s (σ x) h₁)
    (fun x _ h => by simp only [h]; exact freeze_pointwise_minor s (σ x) h₁ (by linarith))
    (fun x _ h => by simp only [h]; exact freeze_pointwise_undef s (σ x) (by linarith))
  refine H.trans ?_
  change (4*w)*a + 2*b + (-4*w)*c ≤ 0
  have htot : a+b+c = T := piece_mass_total C p u s
  have hRT : r*T = a+b := div_mul_cancel₀ _ hm.ne'
  have hWT : w*T = b := div_mul_cancel₀ _ hm.ne'
  have haux := mul_le_mul_of_nonneg_right (freeze_conditioned_error hr' h₁) hm.le
  have ha' := mul_le_mul_of_nonneg_left (show a ≤ a+b by
    linarith [Finset.sum_nonneg (s := C.filter fun x => u x = some (!s))
      (fun x hx => hp x (Finset.mem_filter.mp hx).1)]) (show 0 ≤ 4*w by positivity)
  have hCT : c = (1-r)*T := by nlinarith only [htot,hRT]
  calc
    _ ≤ 4*w*(a+b) + 2*b + (-4*w)*c := by linarith only [ha']
    _ = (4*w*r+2*w-4*w*(1-r))*T := by rw [← hRT, ← hWT, hCT]; ring
    _ ≤ 0 := by simpa [T] using haux

theorem active_raw_error (C : Finset Ω) (p : Ω → ℝ) (u : Ω → Option Bool)
    (σ : Ω → Bool) (s : Bool) (hp : ∀ x ∈ C, 0 ≤ p x) :
    (∑ x ∈ C, p x * (score (σ x) (u x) - realSign (σ x)*realSign s)) ≤
      2*(∑ x ∈ C.filter (fun x => u x = some (!s)),p x) := by
  simpa using finite_three_piece C p u s
    (fun ω => score (σ ω) (u ω)-realSign (σ ω)*realSign s) hp 0 2 0
    (fun ω _ he => by simp only [he]; exact active_pointwise_major s (σ ω))
    (fun ω _ he => by simp only [he]; exact active_pointwise_minor s (σ ω))
    (fun ω _ he => by simp only [he]; exact active_pointwise_undef s (σ ω))

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.freeze_raw_error
#print axioms AbsolutePAC.Partial.active_raw_error
