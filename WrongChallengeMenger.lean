module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace MengerDomination
/-- A ternary digit triple is allowed when at most one of its coordinates equals one. -/
def allowed (x y z : Nat) : Prop :=
  (if x=1 then 1 else 0 : Nat) + (if y=1 then 1 else 0) +
    (if z=1 then 1 else 0) ≤ 1

/-- Recursive digit membership: the low digit triple is allowed and the quotient triple belongs to the preceding level; the zero-level triple is the origin. -/
def valid : Nat → (Nat × Nat × Nat) → Prop
  | 0,p => p=(0,0,0)
  | n+1,p => allowed (p.1%3) (p.2.1%3) (p.2.2%3) ∧
      valid n (p.1/3,p.2.1/3,p.2.2/3)

end MengerDomination

namespace MengerDomination.Specification
/-- A triple of nonnegative integer voxel coordinates. -/
abbrev Point := Nat × Nat × Nat
/-- Literal ternary-digit vertex membership. -/
def vertex (n : Nat) (p : Point) : Prop := MengerDomination.valid n p
/-- Ordinary Manhattan distance on integer voxel coordinates. -/
def distance (p q : Point) : Nat :=
  (p.1-q.1)+(q.1-p.1)+(p.2.1-q.2.1)+(q.2.1-p.2.1)+(p.2.2-q.2.2)+(q.2.2-p.2.2)

/-- Every selected point is a vertex of the specified level. -/
def admissible (n : Nat) (D : Finset Point) : Prop :=
  ∀ p ∈ D, vertex n p
/-- Every graph vertex is selected or has a selected face-neighbor. -/
def dominates (n : Nat) (D : Finset Point) : Prop :=
  ∀ p, vertex n p → p ∈ D ∨ ∃ q ∈ D, distance q p=1
/-- No two selected vertices have Manhattan distance one. -/
def independent (D : Finset Point) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, distance p q ≠ 1
/-- The asserted optimum at level n+1: six for n=0, otherwise four times twenty to the power n plus four. -/
def target (n : Nat) : Nat := if n=0 then 6 else 4*20^n+4
end MengerDomination.Specification

namespace MengerDomination.Specification
-- Independent statement oracle, not imported by the solution.
/-- For every positive level, all dominating sets meet the lower bound and an independent dominating set attains it. -/
theorem main : ∀ n : Nat,
    (∀ D : Finset Point, admissible (n+1) D → dominates (n+1) D → target n+1≤D.card) ∧
    (∃ D : Finset Point, admissible (n+1) D ∧ dominates (n+1) D ∧ independent D ∧ D.card=target n) := by
  sorry
end MengerDomination.Specification
