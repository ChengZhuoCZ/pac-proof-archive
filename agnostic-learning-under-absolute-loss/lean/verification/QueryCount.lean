import AbsolutePaper

/- The prefix queries can be specified without the class or the distribution.
Each query has two indexed endpoint evaluations. No optimality of the count
or distinctness of the arguments is asserted. -/
namespace AbsolutePAC.Risk
open scoped BigOperators
variable {X F : Type*} {n : ℕ}

def endpointQuery (R : ℝ) (u : PrefixSeeds n) (z : Fin n → X × ℝ)
    (x : X) (t : Fin (n+1)) (b : Bool) : Fin (t.val+1) → X × ℝ :=
  let w := appendQuery (takePrefix z t) x
  let v := u t
  let i := v.1.symm (Fin.last t.val)
  fun j => ((w (v.1 j)).1, Function.update
    (filling R ((fun j => (w j).2) ∘ v.1) i v.2) i (if b then R else -R) j)

theorem randomized_endpoint_evaluations (f : F → X → ℝ)
    (R : ℝ) (u : PrefixSeeds n) (z : Fin n → X × ℝ) (x : X) :
    Fintype.card (Fin (n+1) × Bool) = 2*(n+1) ∧
    randomizedLearner f R u z x =
      (∑ t : Fin (n+1), (empiricalData f (endpointQuery R u z x t false) -
        empiricalData f (endpointQuery R u z x t true)) / 2) / (n+1) := by
  constructor
  · simp [Nat.mul_comm]
  · rfl

#print axioms randomized_endpoint_evaluations
end AbsolutePAC.Risk
