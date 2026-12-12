module

public import MengerLocal

@[expose] public section

namespace MengerDomination
open scoped BigOperators
set_option maxRecDepth 10000

/-- Recursive base-three words with one allowed digit triple per position. -/
def Vertex : Nat → Type
  | 0 => Unit
  | n+1 => Vertex n × Digit

instance vertexDecidableEq (n : Nat) : DecidableEq (Vertex n) := by
  induction n with
  | zero => change DecidableEq Unit; infer_instance
  | succ n ih =>
    letI := ih
    change DecidableEq (Vertex n × Digit)
    infer_instance

instance vertexFintype (n : Nat) : Fintype (Vertex n) := by
  induction n with
  | zero => change Fintype Unit; infer_instance
  | succ n ih =>
    letI := vertexDecidableEq n
    letI := ih
    change Fintype (Vertex n × Digit)
    infer_instance

theorem vertex_card (n : Nat) : Fintype.card (Vertex n) = 20^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change Fintype.card (Vertex n × Digit) = _
    rw [Fintype.card_prod,ih,pow_succ]
    simp

def classAt : (n : Nat) → Vertex n → Nat
  | 0,_ => rootClass
  | n+1,v => refineClass (classAt n v.1) v.2

def coordinates : (n : Nat) → Vertex n → Nat × Nat × Nat
  | 0,_ => (0,0,0)
  | n+1,v =>
    let (x,y,z) := coordinates n v.1
    let (u,w,t) := xyz v.2
    (3*x+u,3*y+w,3*z+t)

/-- A Manhattan move either stays within the block or carries
in the parent word, exactly as in ordinary base-three addition. -/
def neighbor : (n : Nat) → Vertex n → Dir → Option (Vertex n)
  | 0,_,_ => none
  | n+1,v,d =>
    match move v.2 d with
    | none => none
    | some (false,b') => some (v.1,b')
    | some (true,b') => (neighbor n v.1 d).map (fun q => (q,b'))

theorem neighbor_reverse (n : Nat) (v w : Vertex n) (d : Dir)
    (h : neighbor n v d=some w) :
    neighbor n w (opposite d)=some v := by
  induction n with
  | zero => simp [neighbor] at h
  | succ n ih =>
    change Vertex n × Digit at v w
    rcases v with ⟨p,b⟩
    rcases w with ⟨q,c⟩
    cases hm : move b d with
    | none => simp [neighbor,hm] at h
    | some t =>
      rcases t with ⟨e,b'⟩
      have hr := move_reverse b d e b' hm
      cases e
      · simp [neighbor,hm] at h
        rcases h with ⟨rfl,rfl⟩
        simp [neighbor,hr]
      · cases hp : neighbor n p d with
        | none =>
          simp only [neighbor,hm,hp] at h
          change (none : Option (Vertex n × Digit)) = some (q,c) at h
          exact nomatch h
        | some a =>
          simp [neighbor,hm,hp] at h
          rcases h with ⟨rfl,rfl⟩
          simp [neighbor,hr,ih p q hp] <;> rfl

def neighborClassAt (n : Nat) (v : Vertex n) (d : Dir) : Nat :=
  ((neighbor n v d).map (classAt n)).getD 0

def stateAt (n : Nat) (v : Vertex n) : State :=
  makeState (classAt n v) (neighborClassAt n v)

theorem state_at (n : Nat) (v : Vertex n) (d : Dir) :
    (stateAt n v).at d = neighborClassAt n v d := by
  fin_cases d <;> rfl

theorem state_center (n : Nat) (v : Vertex n) :
    (stateAt n v).center=classAt n v := rfl

theorem state_root (v : Vertex 0) : stateAt 0 v = rootState := rfl

theorem state_step (n : Nat) (v : Vertex n) (b : Digit) :
    stateAt (n+1) (v,b) = stepState (stateAt n v) b := by
  change makeState (refineClass (classAt n v) b) (neighborClassAt (n+1) (v,b)) =
    makeState (refineClass (classAt n v) b) (fun d =>
      match move b d with
      | none => 0
      | some (e,b') => refineClass (parentClass (stateAt n v) e d) b')
  apply congrArg (makeState (refineClass (classAt n v) b))
  funext d
  simp only [parentClass,state_center,state_at]
  cases hm : move b d with
  | none => simp [neighborClassAt,neighbor,hm]
  | some t =>
    rcases t with ⟨e,b'⟩
    cases e
    · simp [neighborClassAt,neighbor,hm,classAt] <;> rfl
    · cases hp : neighbor n v d with
      | none => simp [neighborClassAt,neighbor,hm,hp,refineClass] <;> rfl
      | some q => simp [neighborClassAt,neighbor,hm,hp,classAt] <;> rfl

def weight : (n : Nat) → Vertex n → Nat
  | 0,_ => 0
  | n+1,v => weightFor (classAt n v.1) v.2

def selected : (n : Nat) → Vertex n → Bool
  | 0,_ => false
  | n+1,v => chosenFor (classAt n v.1) v.2

def weightNeighbor (n : Nat) (v : Vertex n) (d : Dir) : Nat :=
  ((neighbor n v d).map (weight n)).getD 0
def selectedNeighbor (n : Nat) (v : Vertex n) (d : Dir) : Bool :=
  ((neighbor n v d).map (selected n)).getD false

theorem weight_neighbor (n : Nat) (v : Vertex n) (b : Digit) (d : Dir) :
    weightNeighbor (n+1) (v,b) d = neighborWeight (stateAt n v) b d := by
  unfold weightNeighbor neighborWeight
  cases hm : move b d with
  | none => simp [neighbor,hm]
  | some t =>
    rcases t with ⟨e,b'⟩
    cases e
    · simp [neighbor,hm,parentClass,state_center] <;> rfl
    · cases hp : neighbor n v d with
      | none => simp [neighbor,hm,hp,parentClass,state_at,neighborClassAt,weightFor] <;> rfl
      | some q => simp [neighbor,hm,hp,parentClass,state_at,neighborClassAt] <;> rfl

theorem selected_neighbor (n : Nat) (v : Vertex n) (b : Digit) (d : Dir) :
    selectedNeighbor (n+1) (v,b) d = neighborChosen (stateAt n v) b d := by
  unfold selectedNeighbor neighborChosen
  cases hm : move b d with
  | none => simp [neighbor,hm]
  | some t =>
    rcases t with ⟨e,b'⟩
    cases e
    · simp [neighbor,hm,parentClass,state_center] <;> rfl
    · cases hp : neighbor n v d with
      | none => simp [neighbor,hm,hp,parentClass,state_at,neighborClassAt,chosenFor] <;> rfl
      | some q => simp [neighbor,hm,hp,parentClass,state_at,neighborClassAt] <;> rfl

/-- Every local coordinate is in the actual ternary range. -/
theorem digit_bounds : ∀ b : Digit, (xyz b).1≤2 ∧ (xyz b).2.1≤2 ∧ (xyz b).2.2≤2 := by decide

theorem coordinate_bounds (n : Nat) (v : Vertex n) :
    (coordinates n v).1 < 3^n ∧ (coordinates n v).2.1 < 3^n ∧ (coordinates n v).2.2 < 3^n := by
  induction n with
  | zero => simp [coordinates]
  | succ n ih =>
    change Vertex n × Digit at v
    rcases v with ⟨q,b⟩
    obtain ⟨hx,hy,hz⟩ := ih q
    obtain ⟨hu,hw,ht⟩ := digit_bounds b
    change (3*(coordinates n q).1+(xyz b).1 < 3^(n+1)) ∧
      (3*(coordinates n q).2.1+(xyz b).2.1 < 3^(n+1)) ∧
      (3*(coordinates n q).2.2+(xyz b).2.2 < 3^(n+1))
    rw [pow_succ]
    omega

/-- Recursive literal digit predicate on natural coordinate triples. -/
def valid : Nat → (Nat × Nat × Nat) → Prop
  | 0,p => p=(0,0,0)
  | n+1,p => allowed (p.1%3) (p.2.1%3) (p.2.2%3) ∧
      valid n (p.1/3,p.2.1/3,p.2.2/3)

theorem coordinates_valid (n : Nat) (v : Vertex n) : valid n (coordinates n v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Vertex n × Digit at v
    rcases v with ⟨q,b⟩
    obtain ⟨hu,hw,ht⟩ := digit_bounds b
    have hvalid := ih q
    have hx : (3*(coordinates n q).1+(xyz b).1)%3 = (xyz b).1 := by omega
    have hy : (3*(coordinates n q).2.1+(xyz b).2.1)%3 = (xyz b).2.1 := by omega
    have hz : (3*(coordinates n q).2.2+(xyz b).2.2)%3 = (xyz b).2.2 := by omega
    have dx : (3*(coordinates n q).1+(xyz b).1)/3 = (coordinates n q).1 := by omega
    have dy : (3*(coordinates n q).2.1+(xyz b).2.1)/3 = (coordinates n q).2.1 := by omega
    have dz : (3*(coordinates n q).2.2+(xyz b).2.2)/3 = (coordinates n q).2.2 := by omega
    change allowed ((3*(coordinates n q).1+(xyz b).1)%3)
      ((3*(coordinates n q).2.1+(xyz b).2.1)%3)
      ((3*(coordinates n q).2.2+(xyz b).2.2)%3) ∧
      valid n ((3*(coordinates n q).1+(xyz b).1)/3,
        (3*(coordinates n q).2.1+(xyz b).2.1)/3,
        (3*(coordinates n q).2.2+(xyz b).2.2)/3)
    rw [hx,hy,hz,dx,dy,dz]
    refine ⟨?_,hvalid⟩
    exact (digits_exact ⟨(xyz b).1,by omega⟩ ⟨(xyz b).2.1,by omega⟩ ⟨(xyz b).2.2,by omega⟩).mpr ⟨b,rfl⟩

end MengerDomination
#print axioms MengerDomination.vertex_card
#print axioms MengerDomination.neighbor_reverse
#print axioms MengerDomination.state_step
#print axioms MengerDomination.weight_neighbor
#print axioms MengerDomination.selected_neighbor
#print axioms MengerDomination.coordinates_valid
