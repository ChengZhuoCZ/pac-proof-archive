import Definitions
import Radius
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
namespace CriticalEntropy

noncomputable def nL2 {ι : Type*} [Fintype ι] (a : ι → ℝ) : ℝ :=
  Real.sqrt ((∑ i, (a i)^2)/(Fintype.card ι : ℝ))

theorem nL2_nonneg {ι : Type*} [Fintype ι] (a : ι → ℝ) : 0 ≤ nL2 a :=
  Real.sqrt_nonneg _

theorem nL2_sq {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (nL2 a)^2 = (∑ i, (a i)^2)/(Fintype.card ι : ℝ) := by
  unfold nL2
  exact Real.sq_sqrt (by positivity)

theorem nL2_le_of_sq {ι : Type*} [Fintype ι] {a : ι → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : (nL2 a)^2 ≤ r^2) : nL2 a ≤ r := by
  by_contra! hlt
  nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < nL2 a+r by linarith)]

theorem nL2_triangle {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    nL2 (fun i => a i+b i) ≤ nL2 a+nL2 b := by
  by_cases hn : Fintype.card ι = 0
  · simp [nL2,hn]
  have hd : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  have ha := nL2_nonneg a
  have hb := nL2_nonneg b
  have hA := (eq_div_iff hd.ne').mp (nL2_sq a)
  have hB := (eq_div_iff hd.ne').mp (nL2_sq b)
  have hAB := (eq_div_iff hd.ne').mp (nL2_sq (fun i => a i+b i))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  rw [← hA, ← hB] at hcs
  have hc : (∑ i, a i*b i) ≤ (Fintype.card ι:ℝ)*nL2 a*nL2 b := by
    by_contra! hh
    have hmul := mul_pos (sub_pos.mpr hh) (show 0 < (∑ i, a i*b i)+(Fintype.card ι:ℝ)*nL2 a*nL2 b by
      have hnon := mul_nonneg (mul_nonneg hd.le ha) hb
      linarith)
    nlinarith only [hmul,hcs]
  have hsum : (∑ i, (a i+b i)^2) = (∑ i, (a i)^2) + (∑ i, (b i)^2) +
      2*(∑ i, a i*b i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  apply nL2_le_of_sq (add_nonneg ha hb)
  apply (le_of_mul_le_mul_right ?_ hd)
  rw [hAB,hsum, ← hA, ← hB]
  nlinarith only [hc]

noncomputable def liftRow {n : ℕ} (β : ℝ) (q : ℕ)
    (v : Fin n → ℝ) (i : Fin n) (j : Fin q) : ℝ := interleave β (v i) q j

noncomputable def projectCenter {n q : ℕ} (β : ℝ) (y : Fin n → Fin q → ℝ) (i : Fin n) : ℝ :=
  -1 + β*(∑ j, y i j)

theorem liftRow_reconstruct {n q : ℕ} (hq : 0 < q)
    (β : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    projectCenter β (liftRow β q v) i = -1+β*(⌊(v i+1)/β⌋₊ : ℝ) := by
  unfold projectCenter liftRow interleave
  push_cast [← Nat.cast_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (⌊(v i+1)/β⌋₊+j)/q), hermite_nat _ q hq]

theorem quantized_pointwise {n q : ℕ} (hq : 0 < q) {β : ℝ} (hβ : 0 < β)
    (v : Fin n → ℝ) (hv : v ∈ Cube n) (i : Fin n) :
    0 ≤ v i - projectCenter β (liftRow β q v) i ∧
      v i - projectCenter β (liftRow β q v) i < β := by
  rw [liftRow_reconstruct hq]
  have hA := Nat.floor_le (show 0 ≤ (v i+1)/β from
    div_nonneg (by linarith [(hv i).1]) hβ.le)
  have hB := Nat.lt_floor_add_one ((v i+1)/β)
  have hA' := (le_div_iff₀ hβ).mp hA
  have hB' := (div_lt_iff₀ hβ).mp hB
  constructor <;> linarith

theorem quantization_nL2 {n q : ℕ} (hn : 0 < n) (hq : 0 < q) {β : ℝ} (hβ : 0 < β)
    (v : Fin n → ℝ) (hv : v ∈ Cube n) :
    nL2 (fun i => v i-projectCenter β (liftRow β q v) i) ≤ β := by
  apply nL2_le_of_sq hβ.le
  rw [nL2_sq, div_le_iff₀ (by simpa using (show (0:ℝ) < n by exact_mod_cast hn))]
  calc
    _ ≤ ∑ _ : Fin n, β^2 := Finset.sum_le_sum fun i _ => by
      obtain ⟨h₁,h₂⟩ := quantized_pointwise hq hβ v hv i
      nlinarith [mul_nonneg (sub_nonneg.mpr h₂.le) (add_nonneg hβ.le h₁)]
    _ = _ := by simp [mul_comm]

theorem projectCenter_nL2 {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    {β : ℝ} (hβ : 0 ≤ β) (x y : Fin n → Fin q → ℝ) :
    nL2 (fun i => projectCenter β x i-projectCenter β y i) ≤
      ((q:ℝ)*β)*nL2 (fun i : Fin n × Fin q => x i.1 i.2-y i.1 i.2) := by
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have hqp : (0:ℝ) < q := by exact_mod_cast hq
  apply nL2_le_of_sq (mul_nonneg (mul_nonneg hqp.le hβ) (nL2_nonneg _))
  rw [nL2_sq, mul_pow, nL2_sq]
  simp only [Fintype.card_fin, Fintype.card_prod, Nat.cast_mul]
  rw [div_le_iff₀ hnp]
  have hcs (i : Fin n) :
      (projectCenter β x i-projectCenter β y i)^2 ≤
        (β^2*(q:ℝ)) * ∑ j, (x i j-y i j)^2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => x i j-y i j) (fun _ => (1:ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    unfold projectCenter
    rw [show -1 + β*(∑ j, x i j) - (-1 + β*(∑ j, y i j)) =
      β*(∑ j, (x i j-y i j)) by rw [Finset.sum_sub_distrib]; ring, mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg β)]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hcs i)
  rw [← Finset.mul_sum] at hsum
  rw [Fintype.sum_prod_type]
  refine hsum.trans_eq ?_
  field_simp
  ring

theorem pullback_at_critical_radius {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    {γ ε : ℝ} (hγ : 0 < γ) (hγ₂ : γ ≤ 2) (hε : 0 < ε) (hε₁ : ε < 1)
    (hs : γ ≤ (q:ℝ)*(ε/8)) (hs' : (q:ℝ)*(ε/8) < γ+ε/8)
    (v : Fin n → ℝ) (hv : v ∈ Cube n) (y : Fin n → Fin q → ℝ)
    (hy : nL2 (fun i : Fin n × Fin q => liftRow (ε/8) q v i.1 i.2-y i.1 i.2) ≤
      Real.sqrt (1/4+2*(ε^2/4096)) + Real.sqrt (ε^2/4096)) :
    nL2 (fun i => v i-projectCenter (ε/8) y i) < γ/2+ε := by
  have hβ : 0 < ε/8 := by positivity
  have hQ := quantization_nL2 hn hq hβ v hv
  have hP := projectCenter_nL2 hn hq hβ.le (liftRow (ε/8) q v) y
  have hT := nL2_triangle (fun i => v i-projectCenter (ε/8) (liftRow (ε/8) q v) i)
    (fun i => projectCenter (ε/8) (liftRow (ε/8) q v) i-projectCenter (ε/8) y i)
  simp only [sub_add_sub_cancel] at hT
  apply lt_of_le_of_lt hT
  refine lt_of_le_of_lt (add_le_add hQ (hP.trans (mul_le_mul_of_nonneg_left hy (by positivity)))) ?_
  exact interleaved_radius_slack hγ hγ₂ hε hε₁ hs hs'

#print axioms liftRow_reconstruct
#print axioms projectCenter_nL2
#print axioms pullback_at_critical_radius
end CriticalEntropy
