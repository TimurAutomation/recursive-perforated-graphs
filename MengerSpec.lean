module

public import MengerGraph

@[expose] public section

namespace MengerDomination.Specification
abbrev Point := Nat × Nat × Nat
/-- Literal ternary-digit vertex membership. -/
def vertex (n : Nat) (p : Point) : Prop := MengerDomination.valid n p
/-- Ordinary Manhattan distance on integer voxel coordinates. -/
def distance (p q : Point) : Nat :=
  (p.1-q.1)+(q.1-p.1)+(p.2.1-q.2.1)+(q.2.1-p.2.1)+(p.2.2-q.2.2)+(q.2.2-p.2.2)

def admissible (n : Nat) (D : Finset Point) : Prop :=
  ∀ p ∈ D, vertex n p
def dominates (n : Nat) (D : Finset Point) : Prop :=
  ∀ p, vertex n p → p ∈ D ∨ ∃ q ∈ D, distance q p=1
def independent (D : Finset Point) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, distance p q ≠ 1
def target (n : Nat) : Nat := if n=0 then 6 else 4*20^n+4
end MengerDomination.Specification
