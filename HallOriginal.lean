module

public import HallGeometry
public import HallClauses

@[expose] public section

namespace RecursivePerforated.FixedCorner
open RecursivePerforated.Geometry RecursivePerforated.General

abbrev Port (H : Finset Cell) := {p : Cell // p ∈ maskPorts H}
abbrev Receiver (H : Finset Cell) := {p : Cell // p ∈ block H}

theorem hit_symm (p q : Cell) : hit p q ↔ hit q p := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [hit,adjacent,Prod.mk.injEq,Prod.fst,Prod.snd]
  omega

theorem port_res (H : Finset Cell) (p : Port H) : isPort p.val :=
  (maskPorts_mem H p.val.1 p.val.2).mp p.property |>.2

theorem port_hit_exists (H : Finset Cell) (a : Receiver H) :
    ∃ p : Port H, hit a.val p.val := by
  rcases a with ⟨⟨x,y⟩,ha⟩
  obtain ⟨hb,hr⟩ := (block_mem H x y).mp ha
  by_cases hp : portResid x y
  · exact ⟨⟨(x,y),(maskPorts_mem H x y).mpr ⟨hb,hp⟩⟩,Or.inl rfl⟩
  · have hc : x%3≠1 ∧ y%3≠1 := by unfold portResid at hp; omega
    let u : Int := if x%3=0 then x+1 else x-1
    have hu : u/3=x/3 ∧ u%3=1 ∧ (x+1=u ∨ u+1=x) := by
      unfold u
      split_ifs <;> omega
    have hm : (u,y)∈maskPorts H := (maskPorts_mem H u y).mpr
      ⟨by rw [hu.1]; exact hb,Or.inl ⟨hu.2.1,hc.2⟩⟩
    exact ⟨⟨(u,y),hm⟩,Or.inr (Or.inl ⟨rfl,hu.2.2⟩)⟩

theorem port_hit_pair (H : Finset Cell) (a : Receiver H) :
    ∃ p q : Port H, ∀ r : Port H, hit a.val r.val → r=p ∨ r=q := by
  classical
  obtain ⟨p,hp⟩ := port_hit_exists H a
  obtain ⟨u,v,h⟩ := residue_pair a.val.1 a.val.2 ((block_mem H a.val.1 a.val.2).mp a.property).2
  have hh (r : Port H) (hr : hit a.val r.val) : r.val=u ∨ r.val=v := by
    exact h r.val.1 r.val.2 (port_res H r) ((hit_symm _ _).mp hr)
  by_cases hx : ∃ q : Port H, hit a.val q.val ∧ q≠p
  · obtain ⟨q,hq,hn⟩ := hx
    refine ⟨p,q,?_⟩
    intro r hr
    have hne : q.val≠p.val := fun e => hn (Subtype.ext e)
    have h' : r.val=p.val ∨ r.val=q.val := by
      rcases hh p hp with h1|h1 <;> rcases hh q hq with h2|h2 <;>
        rcases hh r hr with h3|h3 <;> simp_all
    exact h'.elim (fun e => Or.inl (Subtype.ext e)) (fun e => Or.inr (Subtype.ext e))
  · push_neg at hx
    exact ⟨p,p,fun r hr => Or.inl (hx r hr)⟩

theorem color_binary (p q : Cell) (h : color p≠color q) :
    color p=0 ↔ ¬color q=0 := by
  unfold color at *
  omega

theorem pair_color (H : Finset Cell) (a : Receiver H) (p q : Port H)
    (hp : hit a.val p.val) (hq : hit a.val q.val) (hn : p≠q) :
    color p.val=0 ↔ ¬color q.val=0 := by
  apply color_binary
  have hne : p.val≠q.val := fun e => hn (Subtype.ext e)
  have hpr := port_res H p
  have hqr := port_res H q
  rcases (block_partition H a.val a.property).2.1 with hpa|hca
  · rcases hp with he|ha
    · rcases hq with hf|hb
      · exact False.elim (hne (he.symm.trans hf))
      · rw [←he]; exact opposing_color _ _ hpa hqr hb
    · rcases hq with hf|hb
      · rw [←hf]; exact Ne.symm (opposing_color _ _ hpa hpr ha)
      · have ep := (opposing_exact _ _ hpa).mp ⟨ha,hpr⟩
        have eq := (opposing_exact _ _ hpa).mp ⟨hb,hqr⟩
        exact False.elim (hne (ep.trans eq.symm))
  · have ha : adjacent a.val p.val := hp.resolve_left (fun e => (block_partition H a.val a.property).2.2 ⟨e.symm ▸ hpr,hca⟩)
    have hb : adjacent a.val q.val := hq.resolve_left (fun e => (block_partition H a.val a.property).2.2 ⟨e.symm ▸ hqr,hca⟩)
    exact corner_ports_color _ _ _ hca hpr hqr ha hb hne

def needs (H C : Finset Cell) (a : Receiver H) : Prop :=
  ¬ ∃ c ∈ C, hit a.val c
def touches (H : Finset Cell) (a : Receiver H) (p : Port H) : Prop := hit a.val p.val
def bans (H C : Finset Cell) (i : Bool) (p : Port H) : Prop :=
  i=true ∧ ∃ c ∈ C, adjacent c p.val
def exclusions (H : Finset Cell) (i : Bool) (p q : Port H) : Prop :=
  i=true ∧ adjacent p.val q.val
def left (H : Finset Cell) (p : Port H) : Prop := color p.val=0

theorem original_clause_feasible (H C : Finset Cell) (i : Bool) (y : Port H → Prop) :
    rawOK (needs H C) (touches H) (bans H C i) (exclusions H i) (flip (left H) y) ↔
      feasible (arrows (left H) (binaryPos (needs H C) (touches H)) (exclusions H i))
        (one (left H) (unaryPos (needs H C) (touches H)) (bans H C i))
        (zero (left H) (unaryPos (needs H C) (touches H)) (bans H C i)) y := by
  rw [clauses_exact (needs H C) (touches H) (bans H C i) (exclusions H i) (flip (left H) y) (port_hit_exists H) (port_hit_pair H)]
  apply flip_exact
  · rintro p q ⟨hn,a,_,hp,hq,_⟩
    exact pair_color H a p q hp hq hn
  · intro p q h
    exact color_binary _ _ (opposing_color _ _ (port_res H p) (port_res H q) h.2)

end RecursivePerforated.FixedCorner
#print axioms RecursivePerforated.FixedCorner.original_clause_feasible
