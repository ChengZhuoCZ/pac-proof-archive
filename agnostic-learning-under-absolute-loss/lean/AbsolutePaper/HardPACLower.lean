import AbsolutePaper.HardPACRates
import AbsolutePaper.HardPACConfidence
import AbsolutePaper.HardPACCorrelation
import AbsolutePaper.LowerArithmetic

open scoped BigOperators
namespace AbsolutePAC.Lower

noncomputable local instance hardPACLowerDecEq {I : Type*} : DecidableEq I := Classical.decEq I
set_option maxHeartbeats 500000

theorem hardPAC_lower {d m n : ℕ} (hd : 0 < d) (hm : 0 < m) {S : Type*} [Fintype S] [Nonempty (Fin d)] [Nonempty (Fin m)]
    (P : Weights S) {R b w a ε δ : ℝ}
    (hR : 0 < R) (hb : R/2 ≤ b) (hw : 0 ≤ w) (hRw : b+w=R)
    (ha : a-w ≤ ε) (he : 0 < ε) (heR : ε ≤ R/24) (hδ : 0 < δ) (hδ' : δ ≤ 1/16)
    (hobs : 4*R*n/(Fintype.card (Fin d × Fin m):ℝ) ≤ ε/2)
    (hvar : 16*R^2/((Fintype.card (Fin d × Fin m):ℝ)*ε^2) ≤ δ)
    (L : S → SampleData (Fin d × Fin m) n → Fin d × Fin m → ℝ)
    (hPAC : ∀ s : Fin d × Fin m → Bool, 1-δ ≤
      (P.prod (uniformWeights (Fin n → Fin d × Fin m))).expect
        (fun z => indicatorBool (HardGood R b w a ε (L z.1 (labelSample s z.2)) s))) :
    (1/32768:ℝ)*(R^2/ε^2)*((d:ℝ)+Real.log (1/δ)) ≤ n := by
  classical
  let β := 12*ε/R
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβ' : β ≤ 1 := (div_le_iff₀ hR).2 (by linarith)
  let Q := P.prod (uniformWeights (Fin n → Fin d × Fin m))
  let H (z : S × (Fin n → Fin d × Fin m)) (s : Fin n → Bool) (i : Fin d × Fin m) :=
    clip R (L z.1 (fun j => (z.2 j,s j)) i)
  have hH (z : S × (Fin n → Fin d × Fin m)) (s : Fin n → Bool) (i : Fin d × Fin m) :
      H z s i ∈ Set.Icc (-R) R := clip_bounded hR.le (L z.1 (fun j => (z.2 j,s j)) i)
  have corr := hardPAC_correlation (J:=Fin d) (K:=Fin m) (S:=S) (n:=n)
    P hR hb hw hRw ha he heR hobs hvar L hPAC
  have H1 := hardPAC_dimension (J:=Fin d) (K:=Fin m) (Z:=S × (Fin n → Fin d × Fin m)) (n:=n)
    (β:=β) (δ:=δ) Q Prod.snd hR hβ.le hβ' hδ' H hH corr
  have H2 := hardPAC_confidence (J:=Fin d) (K:=Fin m) (Z:=S × (Fin n → Fin d × Fin m)) (n:=n)
    (β:=β) (δ:=δ) Q Prod.snd hR hβ.le hβ' H hH corr
  exact lower_constants_join hR he heR hδ hδ' hd (by simpa [β] using H1) H2

#print axioms hardPAC_lower
end AbsolutePAC.Lower
