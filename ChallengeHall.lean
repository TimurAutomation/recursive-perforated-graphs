module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace RecursivePerforated.Geometry
/-- An integer lattice point, representing either a coarse cell or a fine vertex as specified by its use. -/
abbrev Cell := Int × Int

/-- The eight fine-vertex offsets in a 3 by 3 cell after deleting its center. -/
def offsets : Finset Cell :=
  {(0,0),(1,0),(2,0),(2,1),(2,2),(1,2),(0,2),(0,1)}

/-- Embed an offset within the fine block attached to a coarse lattice point. -/
def refineCell (p : Cell × Cell) : Cell :=
  (3*p.1.1+p.2.1,3*p.1.2+p.2.2)

/-- Four-neighbor lattice adjacency: one coordinate is unchanged and the other differs by one. -/
def adjacent (p q : Cell) : Prop :=
  (p.2=q.2 ∧ (p.1+1=q.1 ∨ q.1+1=p.1)) ∨
  (p.1=q.1 ∧ (p.2+1=q.2 ∨ q.2+1=p.2))

/-- No two selected fine vertices are adjacent. -/
def independent (D : Finset Cell) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, ¬ adjacent p q

/-- Closed-neighborhood incidence: equality or four-neighbor adjacency. -/
def hit (p q : Cell) : Prop := p=q ∨ adjacent p q

/-- The four side-middle offsets of the eight-cycle block. -/
def portOffsets : Finset Cell := {(1,0),(2,1),(1,2),(0,1)}

end RecursivePerforated.Geometry

namespace RecursivePerforated.General
open RecursivePerforated.Geometry
/-- The finite union of translated copies of a set of fine offsets, indexed by the coarse mask. -/
def layer (H T : Finset Cell) : Finset Cell := (H ×ˢ T).image refineCell

/-- The fine vertex set associated to an arbitrary finite coarse mask. -/
def block (H : Finset Cell) := layer H offsets

/-- Every fine vertex of the mask lies in the closed neighborhood of some selected vertex. -/
def dominatesMask (H D : Finset Cell) : Prop :=
  ∀ p∈block H, ∃ q∈D, hit p q

/-- The side-middle vertices of all occupied blocks. -/
def maskPorts (H : Finset Cell) := layer H portOffsets

end RecursivePerforated.General

namespace RecursivePerforated.FixedCorner
variable {V : Type*}
/-- Reflexive directed reachability, including the zero-length path and extension by one implication arc. -/
inductive Reach (arc : V → V → Prop) : V → V → Prop
  | refl (v : V) : Reach arc v v
  | step {u v w : V} : Reach arc u v → arc v w → Reach arc u w

/-- A port variable reached from a variable explicitly forced to one. -/
def forcedOne (arc : V → V → Prop) (U1 : V → Prop) (v : V) : Prop :=
  ∃ u, U1 u ∧ Reach arc u v

/-- A port variable from which a variable explicitly forced to zero can be reached. -/
def forcedZero (arc : V → V → Prop) (U0 : V → Prop) (v : V) : Prop :=
  ∃ u, U0 u ∧ Reach arc v u

/-- Neither forced to one nor forced to zero by the implication closures. -/
def free (arc : V → V → Prop) (U1 U0 : V → Prop) (v : V) : Prop :=
  ¬ forcedOne arc U1 v ∧ ¬ forcedZero arc U0 v

/-- The forward forced-one closure and backward forced-zero closure are disjoint. -/
def consistent (arc : V → V → Prop) (U1 U0 : V → Prop) : Prop :=
  ∀ v, forcedOne arc U1 v → ¬ forcedZero arc U0 v

end RecursivePerforated.FixedCorner

namespace RecursivePerforated.FixedCorner
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- Forced ports selected in the original coordinates: forced-one on the left and forced-zero on the right. -/
noncomputable def fixedSelected (arc : V → V → Prop) (U1 U0 L : V → Prop) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => (forcedOne arc U1 v ∧ L v) ∨ (forcedZero arc U0 v ∧ ¬L v))

/-- The finite free port set on the left color class. -/
noncomputable def freeLeft (arc : V → V → Prop) (U1 U0 L : V → Prop) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => free arc U1 U0 v ∧ L v)

/-- The finite free port set on the right color class. -/
noncomputable def freeRight (arc : V → V → Prop) (U1 U0 L : V → Prop) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => free arc U1 U0 v ∧ ¬L v)

/-- Free left ports reachable from some free right port in the given subset. -/
noncomputable def hallNeighbors (arc : V → V → Prop) (U1 U0 L : V → Prop) (X : Finset V) : Finset V := by
  classical
  exact (freeLeft arc U1 U0 L).filter (fun l => ∃ r ∈ X, Reach arc r l)

end RecursivePerforated.FixedCorner

namespace RecursivePerforated.FixedCorner
variable {P A : Type*}
/-- A remaining domination demand whose unique touching port must be selected. -/
def unaryPos (need : A → Prop) (touch : A → P → Prop) (p : P) : Prop :=
  ∃ a, need a ∧ touch a p ∧ ∀ q, touch a q → q=p

/-- Two distinct ports forming exactly the touching set of a remaining domination demand. -/
def binaryPos (need : A → Prop) (touch : A → P → Prop) (p q : P) : Prop :=
  p≠q ∧ ∃ a, need a ∧ touch a p ∧ touch a q ∧ ∀ r, touch a r → r=p ∨ r=q

/-- Unary constraints forcing the color-flipped Boolean variable to one. -/
def one (L pos ban : P → Prop) (p : P) : Prop :=
  (L p ∧ pos p) ∨ (¬L p ∧ ban p)

/-- Unary constraints forcing the color-flipped Boolean variable to zero. -/
def zero (L pos ban : P → Prop) (p : P) : Prop :=
  (¬L p ∧ pos p) ∨ (L p ∧ ban p)

/-- Directed implications obtained from two-port positive demands and negative exclusions after the color flip. -/
def arrows (L : P → Prop) (pos neg : P → P → Prop) (p q : P) : Prop :=
  (¬L p ∧ L q ∧ (pos p q ∨ pos q p)) ∨
  (L p ∧ ¬L q ∧ (neg p q ∨ neg q p))

end RecursivePerforated.FixedCorner

namespace RecursivePerforated.FixedCorner
variable {R L : Type*} [Fintype R] [Fintype L] [DecidableEq R] [DecidableEq L]
/-- A matching represented by an injective assignment from its finite right support to adjacent left vertices. -/
def partialMatching (J : R → L → Prop) (S : Finset R) (f : R → Option L) : Prop :=
  (∀ r ∈ S, ∃ l, f r=some l ∧ J r l) ∧ Set.InjOn f (↑S : Set R)
/-- There is a matching of size n and every partial matching has size at most n. -/
def maximumMatching (J : R → L → Prop) (n : Nat) : Prop :=
  (∃ (S : Finset R) (f : R → Option L), partialMatching J S f ∧ S.card=n) ∧
  ∀ (S : Finset R) (f : R → Option L), partialMatching J S f → S.card≤n

end RecursivePerforated.FixedCorner

namespace RecursivePerforated.FixedCorner
open RecursivePerforated.Geometry RecursivePerforated.General
/-- The four corner residue classes modulo three. -/
def cornerResid (p : Cell) : Prop := p.1%3≠1 ∧ p.2%3≠1

/-- Number the bottom, right, top and left side-middle positions by 0, 1, 2 and 3 respectively. -/
def portSide (p : Cell) : Int :=
  if p.1%3=1 then if p.2%3=0 then 0 else 2
  else if p.1%3=2 then 1 else 3

/-- The two-color class of a port, using the parity of its coarse coordinates and side index. -/
def color (p : Cell) : Int := (p.1/3+p.2/3+portSide p)%2
/-- A fine side-middle vertex of the specified finite mask. -/
abbrev Port (H : Finset Cell) := {p : Cell // p ∈ maskPorts H}

/-- A fine vertex of the specified mask, whose domination must be ensured. -/
abbrev Receiver (H : Finset Cell) := {p : Cell // p ∈ block H}

/-- A receiver not already hit by a chosen corner. -/
def needs (H C : Finset Cell) (a : Receiver H) : Prop :=
  ¬ ∃ c ∈ C, hit a.val c

/-- A candidate port can satisfy a receiver's closed-neighborhood demand. -/
def touches (H : Finset Cell) (a : Receiver H) (p : Port H) : Prop := hit a.val p.val

/-- In independent mode, a port adjacent to a chosen corner cannot be selected. -/
def bans (H C : Finset Cell) (i : Bool) (p : Port H) : Prop :=
  i=true ∧ ∃ c ∈ C, adjacent c p.val

/-- In independent mode, two adjacent ports cannot both be selected. -/
def exclusions (H : Finset Cell) (i : Bool) (p q : Port H) : Prop :=
  i=true ∧ adjacent p.val q.val

/-- The color-zero port class; color one is its complement. -/
def left (H : Finset Cell) (p : Port H) : Prop := color p.val=0

end RecursivePerforated.FixedCorner

namespace RecursivePerforated.FixedCorner.Specification
open RecursivePerforated.Geometry RecursivePerforated.General RecursivePerforated.FixedCorner
/-- The selected corners lie in the mask and, in independent mode, are independent. -/
def validLabel (H C : Finset Cell) (i : Bool) : Prop :=
  (∀ c ∈ C, c∈block H ∧ cornerResid c) ∧ (i=true → independent C)
/-- The implication relation for the given mask, fixed corners and domination mode. -/
def A (H C : Finset Cell) (i : Bool) :=
  arrows (left H) (binaryPos (needs H C) (touches H)) (exclusions H i)
/-- Ports whose color-flipped variables are explicitly forced to one. -/
def U1 (H C : Finset Cell) (i : Bool) :=
  one (left H) (unaryPos (needs H C) (touches H)) (bans H C i)
/-- Ports whose color-flipped variables are explicitly forced to zero. -/
def U0 (H C : Finset Cell) (i : Bool) :=
  zero (left H) (unaryPos (needs H C) (touches H)) (bans H C i)
/-- A valid consistent corner label admits the budget exactly when a free-right subset witnesses sufficient Hall deficiency. -/
def labelHall (H C : Finset Cell) (i : Bool) (k : Int) : Prop :=
  validLabel H C i ∧ consistent (A H C i) (U1 H C i) (U0 H C i) ∧
  ∃ X ⊆ freeRight (A H C i) (U1 H C i) (U0 H C i) (left H),
    (C.card:Int)+(fixedSelected (A H C i) (U1 H C i) (U0 H C i) (left H)).card+
      (freeRight (A H C i) (U1 H C i) (U0 H C i) (left H)).card-k ≤
    (X.card:Int)-(hallNeighbors (A H C i) (U1 H C i) (U0 H C i) (left H) X).card
/-- A dominating subset of the fine mask, with independence also required in independent mode. -/
def original (H D : Finset Cell) (i : Bool) : Prop :=
  D⊆block H ∧ dominatesMask H D ∧ (i=true → independent D)
/-- An original dominating set has exactly the prescribed corner label and size at most the integer budget. -/
def hasLabel (H C : Finset Cell) (i : Bool) (k : Int) : Prop :=
  ∃ D, original H D i ∧ (∀ v, v∈C ↔ v∈D ∧ cornerResid v) ∧ (D.card:Int)≤k
/-- Some original dominating set in the specified mode has size at most the budget. -/
def origBudget (H : Finset Cell) (i : Bool) (k : Int) : Prop :=
  ∃ D, original H D i ∧ (D.card:Int)≤k
/-- Some corner label satisfies the Hall-deficiency budget criterion. -/
def hallBudget (H : Finset Cell) (i : Bool) (k : Int) : Prop :=
  ∃ C, labelHall H C i k
/-- An attained least integer satisfying the given predicate. -/
def minimum (P : Int → Prop) (n : Int) : Prop :=
  P n ∧ ∀ k, P k → n≤k
/-- The least feasible budget for the specified corner label. -/
def labelOpt (H C : Finset Cell) (i : Bool) (k : Int) := minimum (labelHall H C i) k
/-- The least feasible budget over all corner labels. -/
def globalOpt (H : Finset Cell) (i : Bool) (k : Int) := minimum (hallBudget H i) k
end RecursivePerforated.FixedCorner.Specification

namespace RecursivePerforated.FixedCorner.Specification
open RecursivePerforated.Geometry RecursivePerforated.General RecursivePerforated.FixedCorner
/-- The free right ports for the specified mask, label and mode. -/
noncomputable def Rset (H C : Finset Cell) (i : Bool) :=
  freeRight (A H C i) (U1 H C i) (U0 H C i) (left H)
/-- The free left ports for the specified mask, label and mode. -/
noncomputable def Lset (H C : Finset Cell) (i : Bool) :=
  freeLeft (A H C i) (U1 H C i) (U0 H C i) (left H)
/-- The subtype of ports in the free right class. -/
abbrev Right (H C : Finset Cell) (i : Bool) := {p : Port H // p∈Rset H C i}
/-- The subtype of ports in the free left class. -/
abbrev Left (H C : Finset Cell) (i : Bool) := {p : Port H // p∈Lset H C i}
/-- The bipartite graph connecting a free right port to a reachable free left port. -/
def J (H C : Finset Cell) (i : Bool) (r : Right H C i) (l : Left H C i) : Prop :=
  Reach (A H C i) r.val l.val
noncomputable instance (H C : Finset Cell) (i : Bool) : DecidableRel (J H C i) :=
  fun _ _ => Classical.propDecidable _
/-- The number of forced ports selected in the original, unflipped coordinates. -/
noncomputable def forcedCount (H C : Finset Cell) (i : Bool) : Nat :=
  (fixedSelected (A H C i) (U1 H C i) (U0 H C i) (left H)).card

/-- The valid consistent label has cost equal to the selected corners, forced selected ports and maximum matching size. -/
def matchingCost (H C : Finset Cell) (i : Bool) (n : Int) : Prop :=
  validLabel H C i ∧ consistent (A H C i) (U1 H C i) (U0 H C i) ∧
  ∃ m : Nat, maximumMatching (J H C i) m ∧ n=(C.card:Int)+forcedCount H C i+m

end RecursivePerforated.FixedCorner.Specification

-- Independently stated theorem about all original finite masks and all budgets.
namespace RecursivePerforated.FixedCorner.Specification
open RecursivePerforated.Geometry RecursivePerforated.General RecursivePerforated.FixedCorner
/-- The six exact fixed-corner and global budget, optimum, existence and ordinary-versus-independent gap claims from the published theorem. -/
theorem main :
    (∀ H C : Finset Cell, ∀ i : Bool, ∀ k : Int, hasLabel H C i k ↔ labelHall H C i k) ∧
    (∀ H C : Finset Cell, ∀ i : Bool, ∀ k : Int, minimum (hasLabel H C i) k ↔ matchingCost H C i k) ∧
    (∀ H : Finset Cell, ∀ i : Bool, ∀ k : Int, origBudget H i k ↔ hallBudget H i k) ∧
    (∀ H : Finset Cell, ∀ i : Bool, ∀ k : Int, minimum (origBudget H i) k ↔ globalOpt H i k) ∧
    (∀ H : Finset Cell, ∀ i : Bool, ∃ k : Int, globalOpt H i k) ∧
    (∀ H : Finset Cell, ∀ g j : Int, globalOpt H false g → globalOpt H true j →
      g≤j ∧
      (∀ C a b, labelOpt H C false a → labelOpt H C true b →
        g≤a ∧ a≤b ∧ j-g≤(a-g)+(b-a)) ∧
      (∃ C a b, labelOpt H C false a ∧ labelOpt H C true b ∧ j-g=(a-g)+(b-a)) ∧
      (g=j ↔ ∃ C, labelOpt H C false g ∧ labelOpt H C true g)) := by

  sorry
end RecursivePerforated.FixedCorner.Specification
