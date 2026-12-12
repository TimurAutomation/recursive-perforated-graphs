module

public import HallOriginal

@[expose] public section

namespace RecursivePerforated.FixedCorner.Specification
open RecursivePerforated.Geometry RecursivePerforated.General RecursivePerforated.FixedCorner
def validLabel (H C : Finset Cell) (i : Bool) : Prop :=
  (∀ c ∈ C, c∈block H ∧ cornerResid c) ∧ (i=true → independent C)
def A (H C : Finset Cell) (i : Bool) :=
  arrows (left H) (binaryPos (needs H C) (touches H)) (exclusions H i)
def U1 (H C : Finset Cell) (i : Bool) :=
  one (left H) (unaryPos (needs H C) (touches H)) (bans H C i)
def U0 (H C : Finset Cell) (i : Bool) :=
  zero (left H) (unaryPos (needs H C) (touches H)) (bans H C i)
def labelHall (H C : Finset Cell) (i : Bool) (k : Int) : Prop :=
  validLabel H C i ∧ consistent (A H C i) (U1 H C i) (U0 H C i) ∧
  ∃ X ⊆ freeRight (A H C i) (U1 H C i) (U0 H C i) (left H),
    (C.card:Int)+(fixedSelected (A H C i) (U1 H C i) (U0 H C i) (left H)).card+
      (freeRight (A H C i) (U1 H C i) (U0 H C i) (left H)).card-k ≤
    (X.card:Int)-(hallNeighbors (A H C i) (U1 H C i) (U0 H C i) (left H) X).card
def original (H D : Finset Cell) (i : Bool) : Prop :=
  D⊆block H ∧ dominatesMask H D ∧ (i=true → independent D)
def hasLabel (H C : Finset Cell) (i : Bool) (k : Int) : Prop :=
  ∃ D, original H D i ∧ (∀ v, v∈C ↔ v∈D ∧ cornerResid v) ∧ (D.card:Int)≤k
def origBudget (H : Finset Cell) (i : Bool) (k : Int) : Prop :=
  ∃ D, original H D i ∧ (D.card:Int)≤k
def hallBudget (H : Finset Cell) (i : Bool) (k : Int) : Prop :=
  ∃ C, labelHall H C i k
def minimum (P : Int → Prop) (n : Int) : Prop :=
  P n ∧ ∀ k, P k → n≤k
def labelOpt (H C : Finset Cell) (i : Bool) (k : Int) := minimum (labelHall H C i) k
def globalOpt (H : Finset Cell) (i : Bool) (k : Int) := minimum (hallBudget H i) k
end RecursivePerforated.FixedCorner.Specification
