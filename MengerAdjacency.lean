module

public import MengerCoordinates

@[expose] public section

namespace MengerDomination
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def dx (d : Dir) : Int := if d.val=0 then -1 else if d.val=1 then 1 else 0
def dy (d : Dir) : Int := if d.val=2 then -1 else if d.val=3 then 1 else 0
def dz (d : Dir) : Int := if d.val=4 then -1 else if d.val=5 then 1 else 0

def stepRel (p q : Nat × Nat × Nat) (d : Dir) : Prop :=
  (q.1:Int)=(p.1:Int)+dx d ∧
  (q.2.1:Int)=(p.2.1:Int)+dy d ∧
  (q.2.2:Int)=(p.2.2:Int)+dz d

def digitRel (b c : Digit) (d : Dir) (e : Bool) : Prop :=
  let k : Int := if e then -2 else 1
  ((xyz c).1:Int)=((xyz b).1:Int)+k*dx d ∧
  ((xyz c).2.1:Int)=((xyz b).2.1:Int)+k*dy d ∧
  ((xyz c).2.2:Int)=((xyz b).2.2:Int)+k*dz d

instance (b c : Digit) (d : Dir) (e : Bool) : Decidable (digitRel b c d e) := by
  unfold digitRel
  infer_instance

theorem move_rel_0 : ∀ b c : Digit, ∀ e : Bool,
    move b 0=some (e,c) ↔ digitRel b c 0 e := by decide +kernel

theorem move_rel_1 : ∀ b c : Digit, ∀ e : Bool,
    move b 1=some (e,c) ↔ digitRel b c 1 e := by decide +kernel

theorem move_rel_2 : ∀ b c : Digit, ∀ e : Bool,
    move b 2=some (e,c) ↔ digitRel b c 2 e := by decide +kernel

theorem move_rel_3 : ∀ b c : Digit, ∀ e : Bool,
    move b 3=some (e,c) ↔ digitRel b c 3 e := by decide +kernel

theorem move_rel_4 : ∀ b c : Digit, ∀ e : Bool,
    move b 4=some (e,c) ↔ digitRel b c 4 e := by decide +kernel

theorem move_rel_5 : ∀ b c : Digit, ∀ e : Bool,
    move b 5=some (e,c) ↔ digitRel b c 5 e := by decide +kernel

theorem move_rel (b c : Digit) (d : Dir) (e : Bool) :
    move b d=some (e,c) ↔ digitRel b c d e := by
  fin_cases d
  · exact move_rel_0 b c e
  · exact move_rel_1 b c e
  · exact move_rel_2 b c e
  · exact move_rel_3 b c e
  · exact move_rel_4 b c e
  · exact move_rel_5 b c e

def fine (p : Nat × Nat × Nat) (b : Digit) : Nat × Nat × Nat :=
  (3*p.1+(xyz b).1,3*p.2.1+(xyz b).2.1,3*p.2.2+(xyz b).2.2)

theorem fine_step (p q : Nat × Nat × Nat) (b c : Digit) (d : Dir) :
    stepRel (fine p b) (fine q c) d ↔
      (p=q ∧ digitRel b c d false) ∨ (stepRel p q d ∧ digitRel b c d true) := by
  obtain ⟨hb1,hb2,hb3⟩ := digit_bounds b
  obtain ⟨hc1,hc2,hc3⟩ := digit_bounds c
  have eqprod : p=q ↔ p.1=q.1 ∧ p.2.1=q.2.1 ∧ p.2.2=q.2.2 := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨h1,h2,h3⟩; exact Prod.ext h1 (Prod.ext h2 h3)
  rw [eqprod]
  fin_cases d <;> simp [stepRel,fine,digitRel,dx,dy,dz] <;> omega

theorem adjacency_equiv (n : Nat) (v w : Vertex n) (d : Dir) :
    neighbor n v d=some w ↔ stepRel (coordinates n v) (coordinates n w) d := by
  induction n with
  | zero =>
    change Unit at v w
    cases v; cases w
    fin_cases d <;> simp [neighbor,coordinates,stepRel,dx,dy,dz]
  | succ n ih =>
    change Vertex n × Digit at v w
    rcases v with ⟨p,b⟩
    rcases w with ⟨q,c⟩
    change neighbor (n+1) (p,b) d=some (q,c) ↔
      stepRel (fine (coordinates n p) b) (fine (coordinates n q) c) d
    rw [fine_step,←ih]
    rw [show coordinates n p=coordinates n q ↔ p=q from
      ⟨fun h => coordinates_injective n h,congrArg (coordinates n)⟩]
    rw [←move_rel b c d false,←move_rel b c d true]
    cases hm : move b d with
    | none => simp [neighbor,hm]
    | some t =>
      rcases t with ⟨e,b'⟩
      cases e
      · simp [neighbor,hm]
        change (some (p,b') : Option (Vertex n × Digit)) = some (q,c) ↔ _
        simp
      · cases hp : neighbor n p d with
        | none =>
          simp [neighbor,hm,hp]
          change (none : Option (Vertex n × Digit)) ≠ some (q,c)
          simp
        | some a =>
          simp [neighbor,hm,hp]
          change (some (a,b') : Option (Vertex n × Digit)) = some (q,c) ↔ _
          simp

/-- Ordinary Manhattan distance (|a-b| = (a-b)+(b-a) on Nat). -/
def manhattan (p q : Nat × Nat × Nat) : Nat :=
  (p.1-q.1)+(q.1-p.1)+(p.2.1-q.2.1)+(q.2.1-p.2.1)+(p.2.2-q.2.2)+(q.2.2-p.2.2)

theorem manhattan_step (p q : Nat × Nat × Nat) :
    manhattan p q=1 ↔ ∃ d : Dir, stepRel p q d := by
  constructor
  · intro h
    unfold manhattan at h
    by_cases h1 : q.1 < p.1
    · exact ⟨0,by unfold stepRel dx dy dz; norm_num; omega⟩
    by_cases h2 : p.1 < q.1
    · exact ⟨1,by unfold stepRel dx dy dz; norm_num; omega⟩
    by_cases h3 : q.2.1 < p.2.1
    · exact ⟨2,by unfold stepRel dx dy dz; norm_num; omega⟩
    by_cases h4 : p.2.1 < q.2.1
    · exact ⟨3,by unfold stepRel dx dy dz; norm_num; omega⟩
    by_cases h5 : q.2.2 < p.2.2
    · exact ⟨4,by unfold stepRel dx dy dz; norm_num; omega⟩
    · exact ⟨5,by unfold stepRel dx dy dz; norm_num; omega⟩
  · rintro ⟨d,h⟩
    fin_cases d <;> simp [stepRel,dx,dy,dz] at h <;> unfold manhattan <;> omega

theorem original_adjacency (n : Nat) (v w : Vertex n) :
    manhattan (coordinates n v) (coordinates n w)=1 ↔
      ∃ d : Dir, neighbor n v d=some w := by
  rw [manhattan_step]
  exact ⟨fun ⟨d,h⟩ => ⟨d,(adjacency_equiv n v w d).mpr h⟩,
    fun ⟨d,h⟩ => ⟨d,(adjacency_equiv n v w d).mp h⟩⟩

end MengerDomination
#print axioms MengerDomination.original_adjacency
