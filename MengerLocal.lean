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
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

abbrev Digit := Fin 20
abbrev Dir := Fin 6

/-- All 20 allowed ternary digit triples, in lexicographic order. -/
def xyz (b : Digit) : Nat × Nat × Nat :=
  match b.val with
  | 0 => (0,0,0)
  | 1 => (0,0,1)
  | 2 => (0,0,2)
  | 3 => (0,1,0)
  | 4 => (0,1,2)
  | 5 => (0,2,0)
  | 6 => (0,2,1)
  | 7 => (0,2,2)
  | 8 => (1,0,0)
  | 9 => (1,0,2)
  | 10 => (1,2,0)
  | 11 => (1,2,2)
  | 12 => (2,0,0)
  | 13 => (2,0,1)
  | 14 => (2,0,2)
  | 15 => (2,1,0)
  | 16 => (2,1,2)
  | 17 => (2,2,0)
  | 18 => (2,2,1)
  | _ => (2,2,2)

def allowed (x y z : Nat) : Prop :=
  (if x=1 then 1 else 0 : Nat) + (if y=1 then 1 else 0) +
    (if z=1 then 1 else 0) ≤ 1

instance (x y z : Nat) : Decidable (allowed x y z) := by unfold allowed; infer_instance

theorem digits_exact : ∀ x y z : Fin 3,
    allowed x.val y.val z.val ↔ ∃ b : Digit, xyz b = (x.val,y.val,z.val) := by
  decide

theorem digit_injective : ∀ a b : Digit, xyz a=xyz b → a=b := by decide

def directions : List Dir := [0,1,2,3,4,5]
def digitList : List Digit := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
def opposite (d : Dir) : Dir :=
  match d.val with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | _ => 4

def shifted (b : Digit) (d : Dir) : Int × Int × Int :=
  let (x,y,z) := xyz b
  match d.val with
  | 0 => ((x:Int)-1,y,z)
  | 1 => ((x:Int)+1,y,z)
  | 2 => (x,(y:Int)-1,z)
  | 3 => (x,(y:Int)+1,z)
  | 4 => (x,y,(z:Int)-1)
  | _ => (x,y,(z:Int)+1)

/-- Literal Manhattan step on a ternary digit, with an explicit carry bit.
An absent digit (two coordinates equal one) is rejected. -/
def literalMove (b : Digit) (d : Dir) : Option (Bool × Digit) :=
  let (x,y,z) := shifted b d
  let ext := decide (x<0 ∨ 2<x ∨ y<0 ∨ 2<y ∨ z<0 ∨ 2<z)
  let t := ((x%3).toNat,(y%3).toNat,(z%3).toNat)
  (digitList.find? (fun b' => xyz b' == t)).map (fun b' => (ext,b'))

/-- Compact literal certificate; code 0 absent, 1..20 internal,
21..40 external. Verified against literal coordinate semantics. -/
def moveCodes : Array Nat := #[33,9,26,4,23,2,34,0,27,0,1,3,35,10,28,5,2,21,36,0,1,6,25,0,37,0,3,8,0,24,38,11,4,21,28,7,39,0,0,22,6,8,40,12,5,23,7,26,1,13,31,0,30,0,3,15,32,0,0,29,6,18,0,29,32,0,8,20,0,30,0,31,9,21,38,16,35,14,0,22,39,0,13,15,10,23,40,17,14,33,0,24,13,18,37,0,0,25,15,20,0,36,11,26,16,33,40,19,0,27,0,34,18,20,12,28,17,35,19,38]
def move (b : Digit) (d : Dir) : Option (Bool × Digit) :=
  let k := moveCodes.getD (6*b.val+d.val) 0
  if k=0 then none
  else some (decide (21≤k),⟨(k-1)%20,Nat.mod_lt _ (by decide)⟩)

theorem move_literal : ∀ b : Digit, ∀ d : Dir, move b d=literalMove b d := by decide

def reverseCheck (b : Digit) (d : Dir) : Prop :=
  match move b d with
  | none => True
  | some (e,b') => move b' (opposite d)=some (e,b)

instance (b : Digit) (d : Dir) : Decidable (reverseCheck b d) := by
  unfold reverseCheck
  split <;> infer_instance

theorem move_reverse (b : Digit) (d : Dir) (e : Bool) (b' : Digit)
    (h : move b d=some (e,b')) : move b' (opposite d)=some (e,b) := by
  have hh : ∀ b : Digit, ∀ d : Dir, reverseCheck b d := by decide
  simpa only [reverseCheck,h] using hh b d

-- Class code 0 denotes an absent neighbor. Other codes are 1+x*16+y*4+z.
-- x: L=0,R=1, interior residue 0/1/2 = 2/3/4, root=5.
-- y,z: L=0,R=1, interior=2, root=3.
def rootClass : Nat := 96
def cx (c : Nat) : Nat := (c-1)/16
def cy (c : Nat) : Nat := ((c-1)/4)%4
def cz (c : Nat) : Nat := (c-1)%4
def encodeClass (x y z : Nat) : Nat := 1+x*16+y*4+z

def endpoint (a : Nat) : Bool := decide (a=0 ∨ a=1)
def lineClass (c : Nat) : Bool := endpoint (cy c) && endpoint (cz c)
def globalClass (c : Nat) : Bool := endpoint (cx c) && lineClass c
def oddGlobal (c : Nat) : Bool :=
  globalClass c && decide ((cx c+cy c+cz c)%2=1)
def axisRefine (a u root : Nat) : Nat :=
  if (a=0 ∨ a=root) ∧ u=0 then 0
  else if (a=1 ∨ a=root) ∧ u=2 then 1 else 2

def refineClass (c : Nat) (b : Digit) : Nat :=
  if c=0 then 0 else
  let (u,v,t) := xyz b
  let x := if (cx c=0 ∨ cx c=5) ∧ u=0 then 0
    else if (cx c=1 ∨ cx c=5) ∧ u=2 then 1 else u+2
  encodeClass x (axisRefine (cy c) v 3) (axisRefine (cz c) t 3)

def isCorner (b : Digit) : Bool :=
  let (u,v,t) := xyz b
  decide (u≠1 ∧ v≠1 ∧ t≠1)

def evenCorner (b : Digit) : Bool :=
  let (u,v,t) := xyz b
  isCorner b && decide ((u+v+t)%4=0)

def baseChosen (b : Digit) : Bool := decide (b.val=0 ∨ b.val=2 ∨ b.val=6 ∨ b.val=13 ∨ b.val=17 ∨ b.val=19)

/-- The pinned 16-entry Search weight certificate, without interpolation. -/
def tableWeight (k u a b : Nat) : Nat :=
  match k,u,a,b with
  | 0,0,0,0 => 6
  | 0,0,1,2 => 4
  | 0,1,0,2 => 8
  | 0,1,2,2 => 4
  | 0,2,0,1 => 3
  | 0,2,1,2 => 1
  | 1,0,0,0 => 6
  | 1,0,0,1 => 3
  | 1,0,1,2 => 3
  | 1,0,2,2 => 6
  | 1,1,0,2 => 6
  | 3,0,0,0 => 12
  | 3,0,1,2 => 6
  | 3,1,0,2 => 6
  | 3,2,0,1 => 3
  | 3,2,1,2 => 3
  | _,_,_,_ => 0

def weightFor (c : Nat) (b : Digit) : Nat :=
  if c=0 then 0
  else if c=rootClass then if isCorner b then 2 else 1
  else if lineClass c then
    let (u,v,t) := xyz b
    let x := cx c
    let k := if x≤1 then 3 else if x=3 then 1 else 0
    let u' := if x=1 ∨ x=4 then 2-u else if x=3 then min u (2-u) else u
    let v' := if cy c=1 then 2-v else v
    let t' := if cz c=1 then 2-t else t
    tableWeight k u' (min v' t') (max v' t')
  else if isCorner b then 0 else 4

def chosenFor (c : Nat) (b : Digit) : Bool :=
  if c=0 then false
  else if c=rootClass then baseChosen b
  else evenCorner b || (isCorner b && globalClass (refineClass c b))

def scaleFor (c : Nat) : Nat := if c=rootClass then 5 else 12

structure State where
  center : Nat
  xm : Nat
  xp : Nat
  ym : Nat
  yp : Nat
  zm : Nat
  zp : Nat
  deriving DecidableEq, Repr

def State.at (s : State) (d : Dir) : Nat :=
  match d.val with
  | 0 => s.xm | 1 => s.xp | 2 => s.ym | 3 => s.yp | 4 => s.zm | _ => s.zp

def makeState (c : Nat) (f : Dir → Nat) : State :=
  ⟨c,f 0,f 1,f 2,f 3,f 4,f 5⟩

def rootState : State := makeState rootClass (fun _ => 0)

def parentClass (s : State) (e : Bool) (d : Dir) : Nat :=
  if e then s.at d else s.center

def stepState (s : State) (b : Digit) : State :=
  makeState (refineClass s.center b) fun d =>
    match move b d with
    | none => 0
    | some (e,b') => refineClass (parentClass s e d) b'

def neighborWeight (s : State) (b : Digit) (d : Dir) : Nat :=
  match move b d with
  | none => 0
  | some (e,b') => weightFor (parentClass s e d) b'

def neighborChosen (s : State) (b : Digit) (d : Dir) : Bool :=
  match move b d with
  | none => false
  | some (e,b') => chosenFor (parentClass s e d) b'

def localLoad (s : State) (b : Digit) : Nat :=
  weightFor s.center b + ∑ d : Dir, neighborWeight s b d

def localOK (s : State) (b : Digit) : Prop :=
  localLoad s b ≤ scaleFor s.center ∧
  (chosenFor s.center b = true ∨ ∃ d : Dir, neighborChosen s b d = true) ∧
  (chosenFor s.center b = true → ∀ d : Dir, neighborChosen s b d = false)

instance (s : State) (b : Digit) : Decidable (localOK s b) := by
  unfold localOK
  infer_instance

end MengerDomination
#print axioms MengerDomination.digits_exact
#print axioms MengerDomination.digit_injective
#print axioms MengerDomination.move_literal
#print axioms MengerDomination.move_reverse
