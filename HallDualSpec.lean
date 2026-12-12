module

public import HallSpec
public import HallMaximum

@[expose] public section

namespace RecursivePerforated.FixedCorner.Specification
open RecursivePerforated.Geometry RecursivePerforated.General RecursivePerforated.FixedCorner
noncomputable def Rset (H C : Finset Cell) (i : Bool) :=
  freeRight (A H C i) (U1 H C i) (U0 H C i) (left H)
noncomputable def Lset (H C : Finset Cell) (i : Bool) :=
  freeLeft (A H C i) (U1 H C i) (U0 H C i) (left H)
abbrev Right (H C : Finset Cell) (i : Bool) := {p : Port H // p∈Rset H C i}
abbrev Left (H C : Finset Cell) (i : Bool) := {p : Port H // p∈Lset H C i}
def J (H C : Finset Cell) (i : Bool) (r : Right H C i) (l : Left H C i) : Prop :=
  Reach (A H C i) r.val l.val
noncomputable instance (H C : Finset Cell) (i : Bool) : DecidableRel (J H C i) :=
  fun _ _ => Classical.propDecidable _
noncomputable def forcedCount (H C : Finset Cell) (i : Bool) : Nat :=
  (fixedSelected (A H C i) (U1 H C i) (U0 H C i) (left H)).card

def matchingCost (H C : Finset Cell) (i : Bool) (n : Int) : Prop :=
  validLabel H C i ∧ consistent (A H C i) (U1 H C i) (U0 H C i) ∧
  ∃ m : Nat, maximumMatching (J H C i) m ∧ n=(C.card:Int)+forcedCount H C i+m

end RecursivePerforated.FixedCorner.Specification
