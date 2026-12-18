import AbsolutePaper.EntropyTree

namespace AbsolutePAC.Partial

noncomputable def EntropyTree.leafWeights : EntropyTree → List ℝ
  | .leaf _ => [1]
  | .split _ p L R => L.leafWeights.map (p * ·) ++ R.leafWeights.map ((1-p) * ·)

theorem list_sum_scale (p : ℝ) (l : List ℝ) :
    (l.map (p * ·)).sum = p*l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,mul_add]

theorem EntropyTree.leafWeights_sum (T : EntropyTree) : T.leafWeights.sum = 1 := by
  induction T with
  | leaf => simp [EntropyTree.leafWeights]
  | split V p L R ihL ihR =>
    simp [EntropyTree.leafWeights, list_sum_scale, ihL, ihR]

theorem list_entropy_scale (p : ℝ) (l : List ℝ) :
    ((l.map (p * ·)).map Real.negMulLog).sum =
      l.sum * Real.negMulLog p + p * (l.map Real.negMulLog).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,Real.negMulLog_mul,ih]
    ring

theorem EntropyTree.entropy_eq_leaf_entropy (T : EntropyTree) :
    T.entropy = (T.leafWeights.map Real.negMulLog).sum := by
  induction T with
  | leaf => simp [EntropyTree.entropy, EntropyTree.leafWeights]
  | split V p L R ihL ihR =>
    simp only [EntropyTree.entropy,EntropyTree.leafWeights,List.map_append,
      List.sum_append,list_entropy_scale,leafWeights_sum,one_mul,ihL,ihR,splitEntropy]
    ring

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.EntropyTree.entropy_eq_leaf_entropy
