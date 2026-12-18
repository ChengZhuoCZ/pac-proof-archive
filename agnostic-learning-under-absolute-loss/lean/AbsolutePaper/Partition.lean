import AbsolutePaper.PartialPotential
import AbsolutePaper.EntropyTree

namespace AbsolutePAC.Partial

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

def slice (S : Finset (I → Option Bool)) (i : I) (b : Bool) : Finset (I → Option Bool) :=
  S.filter (fun g => g i = some b)

theorem coe_slice (S : Finset (I → Option Bool)) (i : I) (b : Bool) :
    ((slice S i b : Finset _) : Set (I → Option Bool)) = child (S : Set (I → Option Bool)) i b := by
  ext g
  simp [slice, child]

def mass (p : (I → Option Bool) → ℝ) (S : Finset (I → Option Bool)) : ℝ :=
  ∑ g ∈ S, p g

theorem mass_pos (p : (I → Option Bool) → ℝ) (hp : ∀ g, 0 < p g)
    (S : Finset (I → Option Bool)) (he : S.Nonempty) : 0 < mass p S :=
  Finset.sum_pos (fun g _ => hp g) he

theorem mass_mono (p : (I → Option Bool) → ℝ) (hp : ∀ g, 0 < p g)
    {S T : Finset (I → Option Bool)} (h : S ⊆ T) : mass p S ≤ mass p T :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun g _ _ => (hp g).le)

theorem slice_subset (S : Finset (I → Option Bool)) (i : I) (b : Bool) :
    slice S i b ⊆ S := Finset.filter_subset _ _

theorem slices_disjoint (S : Finset (I → Option Bool)) (i : I) (b : Bool) :
    Disjoint (slice S i b) (slice S i (!b)) := by
  rw [Finset.disjoint_left]
  intro g hg hh
  have h := (Finset.mem_filter.mp hg).2
  have h' := (Finset.mem_filter.mp hh).2
  rw [h] at h'
  cases b <;> simp at h'

noncomputable def minority (p : (I → Option Bool) → ℝ)
    (S : Finset (I → Option Bool)) (i : I) : ℝ :=
  min (mass p (slice S i true) / mass p S) (mass p (slice S i false) / mass p S)

theorem minority_le_half (p : (I → Option Bool) → ℝ) (hp : ∀ g, 0 < p g)
    (S : Finset (I → Option Bool)) (hS : S.Nonempty) (i : I) :
    minority p S i ≤ 1/2 := by
  have hsub : slice S i true ∪ slice S i false ⊆ S :=
    Finset.union_subset (slice_subset _ _ _) (slice_subset _ _ _)
  have hm := mass_mono p hp hsub
  unfold mass at hm
  have he : Disjoint (slice S i true) (slice S i false) := slices_disjoint S i true
  rw [Finset.sum_union he] at hm
  have hm' : mass p (slice S i true) / mass p S +
      mass p (slice S i false) / mass p S ≤ 1 := by
    rw [← add_div, div_le_one (mass_pos p hp S hS)]
    exact hm
  unfold minority
  linarith [min_le_left (mass p (slice S i true) / mass p S) (mass p (slice S i false) / mass p S),
    min_le_right (mass p (slice S i true) / mass p S) (mass p (slice S i false) / mass p S)]

theorem good_split_exists [Nonempty I] (p : (I → Option Bool) → ℝ) (hp : ∀ g, 0 < p g)
    (S : Finset (I → Option Bool)) (hS : S.Nonempty) (d : ℕ) {η : ℝ} (hη : 0 < η)
    (hd : ∀ x : Fin (d+1) → I, ¬ Shatters (S : Set (I → Option Bool)) x)
    (hs : (Fintype.card I : ℝ) * η < ∑ i, minority p S i) :
    ∃ (i : I) (b : Bool), let L := slice S i b
      let R := S \ L
      L.Nonempty ∧ R.Nonempty ∧ L.card < S.card ∧ R.card < S.card ∧
      η/2 ≤ mass p L / mass p S ∧ mass p L / mass p S < 1 ∧
      potential (L : Set (I → Option Bool)) d (2/η) ≤ 3*potential (S : Set (I → Option Bool)) d (2/η)/4 ∧
      potential (R : Set (I → Option Bool)) d (2/η) ≤ potential (S : Set (I → Option Bool)) d (2/η) := by
  classical
  obtain ⟨i,hi,hV⟩ := entropy_split_coordinate (S : Set (I → Option Bool)) (by simpa using hS) d hη hd
    (minority p S) (minority_le_half p hp S hS) hs
  have main (b : Bool) (hb : potential (child (S : Set (I → Option Bool)) i b) d (2/η) ≤
      3*potential (S : Set (I → Option Bool)) d (2/η)/4) :
      let L := slice S i b
      let R := S \ L
      L.Nonempty ∧ R.Nonempty ∧ L.card < S.card ∧ R.card < S.card ∧
      η/2 ≤ mass p L / mass p S ∧ mass p L / mass p S < 1 ∧
      potential (L : Set (I → Option Bool)) d (2/η) ≤ 3*potential (S : Set (I → Option Bool)) d (2/η)/4 ∧
      potential (R : Set (I → Option Bool)) d (2/η) ≤ potential (S : Set (I → Option Bool)) d (2/η) := by
    dsimp
    have hbMass (b : Bool) : η/2 ≤ mass p (slice S i b) / mass p S := by
      cases b
      · exact hi.trans (min_le_right _ _)
      · exact hi.trans (min_le_left _ _)
    have hNon (b : Bool) : (slice S i b).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have ho := hbMass b
      simp [h,mass] at ho
      linarith
    have hRsub : slice S i (!b) ⊆ S \ slice S i b := by
      intro g hg
      exact Finset.mem_sdiff.mpr ⟨slice_subset _ _ _ hg,
        fun hh => Finset.disjoint_left.mp (slices_disjoint S i b) hh hg⟩
    have hR := (hNon (!b)).mono hRsub
    have hLproper : slice S i b ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨slice_subset _ _ _, ?_⟩
      intro he
      obtain ⟨g,hg⟩ := hR
      simp [he] at hg
    have hRproper : S \ slice S i b ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
      intro he
      obtain ⟨g,hg⟩ := hNon b
      have hs' : g ∈ S := slice_subset _ _ _ hg
      have ht : g ∈ S \ slice S i b := he.symm ▸ hs'
      exact (Finset.mem_sdiff.mp ht).2 hg
    have hmass : mass p (slice S i b) < mass p S := by
      obtain ⟨g,hg⟩ := hR
      have hh := Finset.mem_sdiff.mp hg
      exact Finset.sum_lt_sum_of_subset hLproper.subset hh.1 hh.2 (hp g) (fun k _ _ => (hp k).le)
    refine ⟨hNon b,hR,Finset.card_lt_card hLproper,Finset.card_lt_card hRproper,
      hbMass b,(div_lt_one (mass_pos p hp S hS)).mpr hmass,?_,?_⟩
    · rwa [coe_slice]
    · exact potential_mono (fun _ h => Finset.sdiff_subset h) d _ (div_nonneg (by norm_num) hη.le)
  rcases le_total (potential (child (S : Set (I → Option Bool)) i true) d (2/η))
      (potential (child (S : Set (I → Option Bool)) i false) d (2/η)) with hh | hh
  · rw [min_eq_left hh] at hV
    exact ⟨i,true,main true hV⟩
  · rw [min_eq_right hh] at hV
    exact ⟨i,false,main false hV⟩

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.good_split_exists

namespace AbsolutePAC.Partial

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

inductive PartitionCert (p : (I → Option Bool) → ℝ) (d : ℕ) (η : ℝ) :
    Finset (I → Option Bool) → EntropyTree → Prop
  | leaf (S : Finset (I → Option Bool))
      (h : (∑ i, minority p S i) ≤ (Fintype.card I : ℝ)*η) :
      PartitionCert p d η S (.leaf (potential (S : Set (I → Option Bool)) d (2/η)))
  | split (S : Finset (I → Option Bool)) (i : I) (b : Bool)
      (left right : EntropyTree)
      (hL : PartitionCert p d η (slice S i b) left)
      (hR : PartitionCert p d η (S \ slice S i b) right) :
      PartitionCert p d η S
        (.split (potential (S : Set (I → Option Bool)) d (2/η)) (mass p (slice S i b)/mass p S) left right)

theorem PartitionCert.root_potential {p : (I → Option Bool) → ℝ} {d : ℕ} {η : ℝ}
    {S : Finset (I → Option Bool)} {T : EntropyTree} (h : PartitionCert p d η S T) :
    T.V = potential (S : Set (I → Option Bool)) d (2/η) := by cases h <;> rfl

theorem certified_partition_exists [Nonempty I] (p : (I → Option Bool) → ℝ)
    (hp : ∀ g, 0 < p g) (d : ℕ) {η : ℝ} (hη : 0 < η)
    (S : Finset (I → Option Bool)) (hS : S.Nonempty)
    (hcut : ∀ x : Fin (d+1) → I, ¬ Shatters (S : Set (I → Option Bool)) x) :
    ∃ T, PartitionCert p d η S T ∧ T.Valid η := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hOne : 1 ≤ potential (S : Set (I → Option Bool)) d (2/η) :=
      one_le_potential _ (by simpa using hS) d _ (div_nonneg (by norm_num) hη.le)
    by_cases hstop : (∑ i, minority p S i) ≤ (Fintype.card I : ℝ)*η
    · exact ⟨_, PartitionCert.leaf S hstop, hOne⟩
    · obtain ⟨i,b,hnL,hnR,hltL,hltR,hpL,hpR,hVL,hVR⟩ :=
        good_split_exists p hp S hS d hη hcut (lt_of_not_ge hstop)
      have hsL : slice S i b ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨slice_subset S i b, fun he => (Nat.ne_of_lt hltL) (congrArg Finset.card he)⟩
      have hsR : S \ slice S i b ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset, fun he => (Nat.ne_of_lt hltR) (congrArg Finset.card he)⟩
      obtain ⟨L,hL,hLV⟩ := ih _ hsL hnL
        (fun x hx => hcut x (shatters_mono (fun _ h => hsL.subset h) hx))
      obtain ⟨R,hR,hRV⟩ := ih _ hsR hnR
        (fun x hx => hcut x (shatters_mono (fun _ h => hsR.subset h) hx))
      refine ⟨_, PartitionCert.split S i b L R hL hR, ?_⟩
      exact ⟨hOne,hpL,hpR,hL.root_potential.trans_le hVL,hR.root_potential.trans_le hVR,hLV,hRV⟩

theorem certified_partition_entropy [Nonempty I] (p : (I → Option Bool) → ℝ)
    (hp : ∀ g, 0 < p g) (d : ℕ) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/2)
    (S : Finset (I → Option Bool)) (hS : S.Nonempty)
    (hcut : ∀ x : Fin (d+1) → I, ¬ Shatters (S : Set (I → Option Bool)) x) :
    ∃ T, PartitionCert p d η S T ∧ T.entropy ≤
      ((1-Real.log (η/2))/Real.log (4/3)) * (d:ℝ) * Real.log (4/η) := by
  obtain ⟨T,hT,hV⟩ := certified_partition_exists p hp d hη S hS hcut
  refine ⟨T,hT,?_⟩
  have hE := EntropyTree.entropy_bound hη (by linarith) T hV
  rw [hT.root_potential] at hE
  have hpot : 0 < potential (S : Set (I → Option Bool)) d (2/η) :=
    lt_of_lt_of_le (by norm_num) (one_le_potential _ (by simpa using hS) d _
      (div_nonneg (by norm_num) hη.le))
  have hlog := Real.log_le_log hpot (potential_upper (S : Set (I → Option Bool)) d hη hη')
  rw [Real.log_pow] at hlog
  have hC : 0 ≤ (1-Real.log (η/2))/Real.log (4/3) := by
    apply div_nonneg
    · have h := Real.log_nonpos (show 0 ≤ η/2 by linarith) (show η/2 ≤ 1 by linarith)
      linarith
    · exact (Real.log_pos (by norm_num)).le
  have h := hE.trans (mul_le_mul_of_nonneg_left hlog hC)
  simpa [mul_assoc] using h

end AbsolutePAC.Partial

#print axioms AbsolutePAC.Partial.certified_partition_entropy
