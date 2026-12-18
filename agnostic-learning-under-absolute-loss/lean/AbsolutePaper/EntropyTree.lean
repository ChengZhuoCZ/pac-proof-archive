import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AbsolutePAC.Partial

noncomputable def splitEntropy (p : ℝ) : ℝ := Real.negMulLog p + Real.negMulLog (1-p)

theorem splitEntropy_le {η p : ℝ} (hη : 0 < η) (hp : η/2 ≤ p) (hp1 : p < 1) :
    splitEntropy p ≤ p*(1-Real.log (η/2)) := by
  have hc : 0 < 1-p := by linarith
  have hp0 : 0 ≤ p := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos hc
  have hw := mul_le_mul_of_nonneg_left hl hc.le
  have hw' : -p ≤ (1-p) * Real.log (1-p) := by
    convert hw using 1
    field_simp
    <;> ring
  have hlog := Real.log_le_log (show 0 < η/2 by linarith) hp
  have hmul := mul_le_mul_of_nonneg_left hlog hp0
  unfold splitEntropy Real.negMulLog
  nlinarith only [hw',hmul]

theorem log_threequarter_decrease {V L : ℝ} (hV : 0 < V) (hL : 0 < L)
    (h : L ≤ 3*V/4) : Real.log L ≤ Real.log V - Real.log (4/3) := by
  have h' : L ≤ (3/4)*V := by linarith
  have hl := Real.log_le_log hL h'
  rw [Real.log_mul (by norm_num) hV.ne'] at hl
  have hrel : Real.log (3/4 : ℝ) = -Real.log (4/3 : ℝ) := by
    rw [show (3/4 : ℝ) = (4/3 : ℝ)⁻¹ by norm_num, Real.log_inv]
  linarith

inductive EntropyTree
  | leaf (V : ℝ)
  | split (V p : ℝ) (left right : EntropyTree)

def EntropyTree.V : EntropyTree → ℝ
  | .leaf V => V
  | .split V _ _ _ => V

noncomputable def EntropyTree.entropy : EntropyTree → ℝ
  | .leaf _ => 0
  | .split _ p L R => splitEntropy p + p * L.entropy + (1-p) * R.entropy

def EntropyTree.Valid (η : ℝ) : EntropyTree → Prop
  | .leaf V => 1 ≤ V
  | .split V p L R =>
      1 ≤ V ∧ η/2 ≤ p ∧ p < 1 ∧ L.V ≤ 3*V/4 ∧ R.V ≤ V ∧ L.Valid η ∧ R.Valid η

theorem EntropyTree.valid_one_le {η : ℝ} {T : EntropyTree} (h : T.Valid η) : 1 ≤ T.V := by
  cases T with
  | leaf V => exact h
  | split V p L R => exact h.1

theorem EntropyTree.entropy_bound {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (T : EntropyTree) (hT : T.Valid η) :
    T.entropy ≤ ((1-Real.log (η/2))/Real.log (4/3)) * Real.log T.V := by
  let C := (1-Real.log (η/2))/Real.log (4/3)
  have hden : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  have hC : 0 ≤ C := by
    apply div_nonneg _ hden.le
    have hlog := Real.log_nonpos (show 0 ≤ η/2 by linarith) (show η/2 ≤ 1 by linarith)
    linarith
  have hEq : C * Real.log (4/3) = 1-Real.log (η/2) := by
    dsimp [C]
    field_simp
  change T.entropy ≤ C * Real.log T.V
  induction T with
  | leaf V =>
    change 0 ≤ C * Real.log V
    exact mul_nonneg hC (Real.log_nonneg hT)
  | split V p L R ihL ihR =>
    obtain ⟨hV,hp,hp',hL,hR,hVL,hVR⟩ := hT
    have hp0 : 0 ≤ p := by linarith
    have hp'0 : 0 ≤ 1-p := by linarith
    have hl := log_threequarter_decrease (show 0 < V by linarith)
      (lt_of_lt_of_le (by norm_num) (valid_one_le hVL)) hL
    have hr := Real.log_le_log (lt_of_lt_of_le (by norm_num) (valid_one_le hVR)) hR
    have hl' := mul_le_mul_of_nonneg_left ((ihL hVL).trans (mul_le_mul_of_nonneg_left hl hC)) hp0
    have hr' := mul_le_mul_of_nonneg_left ((ihR hVR).trans (mul_le_mul_of_nonneg_left hr hC)) hp'0
    have hs := splitEntropy_le hη hp hp'
    rw [← hEq] at hs
    change splitEntropy p + p * L.entropy + (1-p) * R.entropy ≤ C * Real.log V
    nlinarith only [hl',hr',hs]

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.splitEntropy_le
#print axioms AbsolutePAC.Partial.EntropyTree.entropy_bound
