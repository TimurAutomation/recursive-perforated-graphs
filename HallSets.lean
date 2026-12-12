module

public import HallOriginal

@[expose] public section

namespace RecursivePerforated.FixedCorner
open RecursivePerforated.Geometry RecursivePerforated.General

def labelOK (H C : Finset Cell) (i : Bool) : Prop :=
  (∀ c ∈ C, c∈block H ∧ cornerResid c) ∧ (i=true → independent C)
noncomputable def portSelection (H : Finset Cell) (x : Port H → Prop) : Finset Cell := by
  classical
  exact (Finset.univ.filter x).image Subtype.val
theorem mem_portSelection (H : Finset Cell) (x : Port H → Prop) (v : Cell) :
    v∈portSelection H x ↔ ∃ p : Port H, p.val=v ∧ x p := by
  classical
  unfold portSelection
  simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨p,hp,he⟩; exact ⟨p,he,hp⟩
  · rintro ⟨p,he,hp⟩; exact ⟨p,hp,he⟩

theorem label_union_card (H C : Finset Cell) (i : Bool) (x : Port H → Prop)
    (hc : labelOK H C i) :
    (C ∪ portSelection H x).card=C.card+(portSelection H x).card := by
  classical
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro v hv hs
  obtain ⟨p,rfl,hp⟩ := (mem_portSelection H x v).mp hs
  exact (block_partition H p.val (hc.1 _ hv).1).2.2 ⟨port_res H p,(hc.1 _ hv).2⟩

theorem adj_symm (p q : Cell) (h : adjacent p q) : adjacent q p := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [adjacent,Prod.fst,Prod.snd] at *
  omega

theorem union_original (H C : Finset Cell) (i : Bool) (x : Port H → Prop)
    (hc : labelOK H C i) :
    rawOK (needs H C) (touches H) (bans H C i) (exclusions H i) x ↔
      dominatesMask H (C ∪ portSelection H x) ∧ (i=true → independent (C ∪ portSelection H x)) := by
  classical
  constructor
  · intro h
    constructor
    · intro v hv
      let a : Receiver H := ⟨v,hv⟩
      by_cases he : ∃ c ∈ C, hit v c
      · obtain ⟨c,hc,hh⟩ := he
        exact ⟨c,Finset.mem_union.mpr (Or.inl hc),hh⟩
      · obtain ⟨p,hp,hx⟩ := h.1 a he
        exact ⟨p.val,Finset.mem_union.mpr (Or.inr ((mem_portSelection H x _).mpr ⟨p,rfl,hx⟩)),hp⟩
    · intro hi v hv w hw ha
      rcases Finset.mem_union.mp hv with hv|hv <;> rcases Finset.mem_union.mp hw with hw|hw
      · exact hc.2 hi v hv w hw ha
      · obtain ⟨p,rfl,hx⟩ := (mem_portSelection H x w).mp hw
        exact h.2.1 p ⟨hi,v,hv,ha⟩ hx
      · obtain ⟨p,rfl,hx⟩ := (mem_portSelection H x v).mp hv
        exact h.2.1 p ⟨hi,w,hw,adj_symm _ _ ha⟩ hx
      · obtain ⟨p,rfl,hx⟩ := (mem_portSelection H x v).mp hv
        obtain ⟨q,rfl,hy⟩ := (mem_portSelection H x w).mp hw
        exact h.2.2 p q ⟨hi,ha⟩ ⟨hx,hy⟩
  · rintro ⟨hd,hi⟩
    refine ⟨?_,?_,?_⟩
    · intro a ha
      obtain ⟨v,hv,hh⟩ := hd a.val a.property
      rcases Finset.mem_union.mp hv with hv|hv
      · exact False.elim (ha ⟨v,hv,hh⟩)
      · obtain ⟨p,rfl,hx⟩ := (mem_portSelection H x v).mp hv
        exact ⟨p,hh,hx⟩
    · rintro p ⟨hm,c,hc,h⟩ hx
      exact hi hm c (Finset.mem_union.mpr (Or.inl hc)) p.val
        (Finset.mem_union.mpr (Or.inr ((mem_portSelection H x _).mpr ⟨p,rfl,hx⟩))) h
    · rintro p q ⟨hm,ha⟩ ⟨hx,hy⟩
      exact hi hm p.val (Finset.mem_union.mpr (Or.inr ((mem_portSelection H x _).mpr ⟨p,rfl,hx⟩)))
        q.val (Finset.mem_union.mpr (Or.inr ((mem_portSelection H x _).mpr ⟨q,rfl,hy⟩))) ha

theorem union_subset_block (H C : Finset Cell) (i : Bool) (x : Port H → Prop)
    (hc : labelOK H C i) : C ∪ portSelection H x ⊆ block H := by
  intro v hv
  rcases Finset.mem_union.mp hv with h|h
  · exact (hc.1 v h).1
  · obtain ⟨p,rfl,_⟩ := (mem_portSelection H x v).mp h
    exact maskPorts_subset H p.property

theorem flip_card (H : Finset Cell) (y : Port H → Prop) :
    (portSelection H (flip (left H) y)).card=(allSelected (left H) y).card := by
  classical
  unfold portSelection allSelected
  exact Finset.card_image_of_injective _ Subtype.val_injective

noncomputable def cornerPart (D : Finset Cell) : Finset Cell := by
  classical
  exact D.filter cornerResid

theorem cornerPart_mem (D : Finset Cell) (v : Cell) :
    v ∈ cornerPart D ↔ v∈D ∧ cornerResid v := by
  classical
  unfold cornerPart
  exact Finset.mem_filter

theorem split_original (H D : Finset Cell) (hs : D⊆block H) :
    cornerPart D ∪ portSelection H (fun p => p.val∈D)=D := by
  classical
  ext v
  rw [Finset.mem_union,cornerPart_mem,mem_portSelection]
  constructor
  · rintro (h|⟨p,rfl,h⟩)
    · exact h.1
    · exact h
  · intro hv
    have hh := block_partition H v (hs hv)
    rcases hh.2.1 with h|h
    · exact Or.inr ⟨⟨v,hh.1.mpr h⟩,rfl,hv⟩
    · exact Or.inl ⟨hv,h⟩

theorem split_label (H D : Finset Cell) (i : Bool) (hs : D⊆block H)
    (hi : i=true → independent D) : labelOK H (cornerPart D) i := by
  constructor
  · intro v hv
    have h := (cornerPart_mem D v).mp hv
    exact ⟨hs h.1,h.2⟩
  · intro he v hv w hw
    exact hi he v ((cornerPart_mem D v).mp hv).1 w ((cornerPart_mem D w).mp hw).1

theorem junction_independent (C : Finset Cell)
    (hc : ∀ v ∈ C, cornerResid v) :
    independent C ↔ ∀ v ∈ C, ∀ w ∈ C, junction v=junction w → ¬adjacent v w := by
  constructor
  · intro h v hv w hw _
    exact h v hv w hw
  · intro h v hv w hw ha
    exact h v hv w hw (corner_edge_junction _ _ (hc v hv) (hc w hw) ha) ha

end RecursivePerforated.FixedCorner
#print axioms RecursivePerforated.FixedCorner.union_original
#print axioms RecursivePerforated.FixedCorner.split_original
#print axioms RecursivePerforated.FixedCorner.junction_independent
