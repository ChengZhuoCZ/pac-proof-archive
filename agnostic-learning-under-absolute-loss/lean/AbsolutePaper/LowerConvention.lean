import AbsolutePaper.LowerMain
import AbsolutePaper.WidthBridge

namespace AbsolutePAC.Lower

/-- At a positive gap, a shattered indexed list cannot contain a repeated input. -/
theorem familyShatters_injective_of_pos {I T : Type*} {F : Set (I→ℝ)} {γ : ℝ}
    (hγ : 0 < γ) {x : T→I} (h : FamilyShatters F γ x) :
    Function.Injective x := by
  classical
  obtain ⟨r,hr⟩ := h
  intro i j hij
  by_contra hne
  let σ₁ := Function.update (fun _ : T => false) i true
  let σ₂ := Function.update (fun _ : T => false) j true
  obtain ⟨f,_,hf⟩ := hr σ₁
  obtain ⟨g,_,hg⟩ := hr σ₂
  have hfi : γ/2 ≤ f (x i)-r i := by simpa [σ₁,sign] using hf i
  have hfj : γ/2 ≤ -(f (x j)-r j) := by simpa [σ₁,sign,Function.update_of_ne (Ne.symm hne)] using hf j
  have hgi : γ/2 ≤ -(g (x i)-r i) := by simpa [σ₂,sign,Function.update_of_ne hne] using hg i
  have hgj : γ/2 ≤ g (x j)-r j := by simpa [σ₂,sign] using hg j
  rw [hij] at hfi hgi
  linarith

/-- The two files use the same positive-gap fat shattering convention. -/
theorem familyShatters_iff_listFatShatters {I : Type*} {m : ℕ} (F : Set (I→ℝ))
    {γ : ℝ} (hγ : 0 < γ) (x : Fin m→I) :
    FamilyShatters F γ x ↔
      AbsolutePAC.Threshold.ListFatShatters (fun f : F => f.val) x (γ/2) := by
  constructor
  · intro h
    refine ⟨familyShatters_injective_of_pos hγ h,?_⟩
    obtain ⟨r,hr⟩ := h
    refine ⟨r,fun σ => ?_⟩
    obtain ⟨f,hf,hh⟩ := hr σ
    exact ⟨⟨f,hf⟩,hh⟩
  · rintro ⟨_,r,hr⟩
    refine ⟨r,fun σ => ?_⟩
    obtain ⟨⟨f,hf⟩,hh⟩ := hr σ
    exact ⟨f,hf,hh⟩

end AbsolutePAC.Lower

#print axioms AbsolutePAC.Lower.familyShatters_iff_listFatShatters
