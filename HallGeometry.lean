module

public import Generalization

@[expose] public section

namespace RecursivePerforated.FixedCorner
open RecursivePerforated.Geometry RecursivePerforated.General

/-- Literal corner and port classes, reusing the exact recursive block geometry. -/
def cornerResid (p : Cell) : Prop := p.1%3≠1 ∧ p.2%3≠1
def isPort (p : Cell) : Prop := portResid p.1 p.2
def coarse (p : Cell) : Cell := (p.1/3,p.2/3)
def junction (p : Cell) : Cell := ((p.1+1)/3,(p.2+1)/3)

def portSide (p : Cell) : Int :=
  if p.1%3=1 then if p.2%3=0 then 0 else 2
  else if p.1%3=2 then 1 else 3

def color (p : Cell) : Int := (p.1/3+p.2/3+portSide p)%2

def opposing (p : Cell) : Cell :=
  if p.1%3=1 then
    if p.2%3=0 then (p.1,p.2-1) else (p.1,p.2+1)
  else if p.1%3=2 then (p.1+1,p.2) else (p.1-1,p.2)

theorem block_partition (H : Finset Cell) (p : Cell) (hp : p∈block H) :
    (p∈maskPorts H ↔ isPort p) ∧ (isPort p ∨ cornerResid p) ∧ ¬(isPort p ∧ cornerResid p) := by
  rcases p with ⟨x,y⟩
  have hh := (block_mem H x y).mp hp
  rw [maskPorts_mem]
  simp only [isPort,cornerResid,portResid,Prod.fst,Prod.snd] at *
  tauto

theorem corner_edge_junction (p q : Cell) (hp : cornerResid p) (hq : cornerResid q)
    (h : adjacent p q) : junction p=junction q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [cornerResid,junction,adjacent,Prod.fst,Prod.snd,Prod.mk.injEq] at *
  constructor <;> omega

theorem corner_port_local (p q : Cell) (hp : cornerResid p) (hq : isPort q)
    (h : adjacent p q) : coarse p=coarse q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [cornerResid,isPort,portResid,coarse,adjacent,Prod.fst,Prod.snd,Prod.mk.injEq] at *
  constructor <;> omega

theorem opposing_exact (p q : Cell) (hp : isPort p) :
    (adjacent p q ∧ isPort q) ↔ q=opposing p := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [isPort,portResid,opposing,adjacent,Prod.fst,Prod.snd] at *
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem opposing_color (p q : Cell) (hp : isPort p) (hq : isPort q)
    (h : adjacent p q) : color p≠color q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [isPort,portResid,adjacent,color,portSide,Prod.fst,Prod.snd] at *
  split_ifs <;> omega

theorem corner_ports_color (c p q : Cell) (hc : cornerResid c)
    (hp : isPort p) (hq : isPort q) (h1 : adjacent c p) (h2 : adjacent c q)
    (hn : p≠q) : color p≠color q := by
  have hcp := corner_port_local c p hc hp h1
  have hcq := corner_port_local c q hc hq h2
  rcases c with ⟨x,y⟩
  rcases p with ⟨u,v⟩
  rcases q with ⟨s,t⟩
  have hne : u ≠ s ∨ v ≠ t := by
    by_contra h
    push_neg at h
    exact hn (Prod.ext h.1 h.2)
  simp only [cornerResid,isPort,portResid,adjacent,color,portSide,coarse,Prod.fst,Prod.snd,Prod.mk.injEq] at *
  rcases hne with hne | hne <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> split_ifs <;> omega

end RecursivePerforated.FixedCorner
#print axioms RecursivePerforated.FixedCorner.block_partition
#print axioms RecursivePerforated.FixedCorner.corner_edge_junction
#print axioms RecursivePerforated.FixedCorner.opposing_exact
#print axioms RecursivePerforated.FixedCorner.opposing_color
#print axioms RecursivePerforated.FixedCorner.corner_ports_color
