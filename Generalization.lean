module

public import Geometry

@[expose] public section


namespace RecursivePerforated.General
open RecursivePerforated.Geometry
open scoped BigOperators

/-- Arbitrary finite coarse mask, not necessarily connected or recursive. -/
def layer (H T : Finset Cell) : Finset Cell := (H ×ˢ T).image refineCell
def block (H : Finset Cell) := layer H offsets

def boundedOffsets (T : Finset Cell) : Prop :=
  ∀ p∈T, 0≤p.1 ∧ p.1<3 ∧ 0≤p.2 ∧ p.2<3

theorem layer_card (H T : Finset Cell) (ht : boundedOffsets T) :
    (layer H T).card=H.card*T.card := by
  unfold layer
  rw [Finset.card_image_of_injOn (refine_inj _ _ ht),Finset.card_product]

theorem layer_mem (H T : Finset Cell) (ht : boundedOffsets T) (x y : Int) :
    (x,y)∈layer H T ↔ (x/3,y/3)∈H ∧ (x%3,y%3)∈T := by
  unfold layer
  constructor
  · intro h
    obtain ⟨⟨⟨a,b⟩,⟨u,v⟩⟩,hp,he⟩ := Finset.mem_image.mp h
    obtain ⟨hc,ho⟩ := Finset.mem_product.mp hp
    have hh := ht _ ho
    change (3*a+u,3*b+v)=(x,y) at he
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    dsimp at ex ey hh
    have hx : x/3=a := by omega
    have hy : y/3=b := by omega
    have rx : x%3=u := by omega
    have ry : y%3=v := by omega
    simpa only [hx,hy,rx,ry] using And.intro hc ho
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨((x/3,y/3),(x%3,y%3)),Finset.mem_product.mpr h,?_⟩
    change (3*(x/3)+x%3,3*(y/3)+y%3)=(x,y)
    congr 1 <;> omega

theorem offsets_bounded : boundedOffsets offsets := by
  rintro ⟨x,y⟩ h
  have hh := (mem_offsets x y).mp h
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1⟩

theorem block_card (H : Finset Cell) : (block H).card=8*H.card := by
  rw [block,layer_card _ _ offsets_bounded]
  have hc : offsets.card=8 := by decide
  rw [hc]
  omega

theorem block_mem (H : Finset Cell) (x y : Int) :
    (x,y)∈block H ↔ (x/3,y/3)∈H ∧ ¬(x%3=1 ∧ y%3=1) := by
  rw [block,layer_mem _ _ offsets_bounded,mem_offsets]
  constructor
  · intro h
    exact ⟨h.1,h.2.2.2.2.2⟩
  · intro h
    exact ⟨h.1,by omega⟩

def dominatesMask (H D : Finset Cell) : Prop :=
  ∀ p∈block H, ∃ q∈D, hit p q

noncomputable def sources (H : Finset Cell) : Finset Cell := by
  classical
  exact H.filter (fun p => (p.1-1,p.2)∉H ∧ (p.1,p.2-1)∉H)

noncomputable def sinks (H : Finset Cell) : Finset Cell := by
  classical
  exact H.filter (fun p => (p.1+1,p.2)∉H ∧ (p.1,p.2+1)∉H)

theorem sources_mem (H : Finset Cell) (a b : Int) :
    (a,b)∈sources H ↔ (a,b)∈H ∧ (a-1,b)∉H ∧ (a,b-1)∉H := by
  classical
  simp [sources]

theorem sinks_mem (H : Finset Cell) (a b : Int) :
    (a,b)∈sinks H ↔ (a,b)∈H ∧ (a+1,b)∉H ∧ (a,b+1)∉H := by
  classical
  simp [sinks]

theorem diagonal_bounded : boundedOffsets diagonalOffsets := by
  rintro ⟨x,y⟩ h
  simp [diagonalOffsets,Prod.mk.injEq] at h
  omega

theorem singleton_bounded (a b : Int) (ha : 0≤a ∧ a<3) (hb : 0≤b ∧ b<3) :
    boundedOffsets ({(a,b)} : Finset Cell) := by
  rintro p hp
  rw [Finset.mem_singleton.mp hp]
  exact ⟨ha.1,ha.2,hb.1,hb.2⟩

def sourceOffset : Finset Cell := {(0,0)}
def sinkOffset : Finset Cell := {(2,2)}

theorem source_bounded : boundedOffsets sourceOffset := singleton_bounded 0 0 (by decide) (by decide)
theorem sink_bounded : boundedOffsets sinkOffset := singleton_bounded 2 2 (by decide) (by decide)

noncomputable def coverMask (H : Finset Cell) :=
  layer H diagonalOffsets ∪ layer (sources H) sourceOffset ∪ layer (sinks H) sinkOffset

theorem coverMask_mem (H : Finset Cell) (x y : Int) :
    (x,y)∈coverMask H ↔ (x/3,y/3)∈H ∧
      (((x%3=0 ∧ y%3=2) ∨ (x%3=2 ∧ y%3=0)) ∨
       (x%3=0 ∧ y%3=0 ∧ (x/3-1,y/3)∉H ∧ (x/3,y/3-1)∉H) ∨
       (x%3=2 ∧ y%3=2 ∧ (x/3+1,y/3)∉H ∧ (x/3,y/3+1)∉H)) := by
  classical
  unfold coverMask
  simp only [Finset.mem_union]
  rw [layer_mem H diagonalOffsets diagonal_bounded x y,
    layer_mem (sources H) sourceOffset source_bounded x y,
    layer_mem (sinks H) sinkOffset sink_bounded x y,
    sources_mem,sinks_mem]
  simp only [diagonalOffsets,sourceOffset,sinkOffset,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  tauto

theorem coverMask_card (H : Finset Cell) :
    (coverMask H).card=2*H.card+(sources H).card+(sinks H).card := by
  classical
  have ds : Disjoint (layer H diagonalOffsets) (layer (sources H) sourceOffset) := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ hp hq
    have hp' := ((layer_mem _ _ diagonal_bounded x y).mp hp).2
    have hq' := ((layer_mem _ _ source_bounded x y).mp hq).2
    simp [diagonalOffsets,sourceOffset,Prod.mk.injEq] at hp' hq'
    omega
  have dt : Disjoint (layer H diagonalOffsets ∪ layer (sources H) sourceOffset) (layer (sinks H) sinkOffset) := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ hp hq
    have hq' := ((layer_mem _ _ sink_bounded x y).mp hq).2
    simp [sinkOffset,Prod.mk.injEq] at hq'
    rcases Finset.mem_union.mp hp with hp|hp
    · have hp' := ((layer_mem _ _ diagonal_bounded x y).mp hp).2
      simp [diagonalOffsets,Prod.mk.injEq] at hp'
      omega
    · have hp' := ((layer_mem _ _ source_bounded x y).mp hp).2
      simp [sourceOffset,Prod.mk.injEq] at hp'
      omega
  unfold coverMask
  rw [Finset.card_union_of_disjoint dt,Finset.card_union_of_disjoint ds,
    layer_card _ _ diagonal_bounded,layer_card _ _ source_bounded,layer_card _ _ sink_bounded]
  have hd : diagonalOffsets.card=2 := by decide
  have hs : sourceOffset.card=1 := by decide
  have ht : sinkOffset.card=1 := by decide
  rw [hd,hs,ht]
  omega

theorem coverMask_subset (H : Finset Cell) : coverMask H⊆block H := by
  rintro ⟨x,y⟩ h
  have h := (coverMask_mem H x y).mp h
  exact (block_mem H x y).mpr ⟨h.1,by omega⟩

theorem diag_in (H : Finset Cell) (x y : Int) (h : (x/3,y/3)∈H)
    (hr : (x%3=0 ∧ y%3=2) ∨ (x%3=2 ∧ y%3=0)) : (x,y)∈coverMask H :=
  (coverMask_mem H x y).mpr ⟨h,Or.inl hr⟩

theorem coverMask_dominates (H : Finset Cell) : dominatesMask H (coverMask H) := by
  rintro ⟨x,y⟩ hp
  have h := (block_mem H x y).mp hp
  have cases : (x%3=0 ∧ y%3=0) ∨ (x%3=2 ∧ y%3=2) ∨
    (x%3=0 ∧ y%3=2 ∨ x%3=2 ∧ y%3=0) ∨
    (x%3=0 ∧ y%3=1) ∨ (x%3=1 ∧ y%3=2) ∨
    (x%3=2 ∧ y%3=1) ∨ (x%3=1 ∧ y%3=0) := by omega
  rcases cases with h00|h22|hd|h01|h12|h21|h10
  · by_cases hl : (x/3-1,y/3)∈H
    · refine ⟨(x-1,y),diag_in _ _ _ ?_ (by omega),Or.inr ?_⟩
      · have hx : (x-1)/3=x/3-1 := by omega
        rw [hx]; exact hl
      · simp [adjacent]
    by_cases hr : (x/3,y/3-1)∈H
    · refine ⟨(x,y-1),diag_in _ _ _ ?_ (by omega),Or.inr ?_⟩
      · have hy : (y-1)/3=y/3-1 := by omega
        rw [hy]; exact hr
      · simp [adjacent]
    exact ⟨(x,y),(coverMask_mem _ _ _).mpr ⟨h.1,Or.inr (Or.inl ⟨h00.1,h00.2,hl,hr⟩)⟩,Or.inl rfl⟩
  · by_cases hl : (x/3+1,y/3)∈H
    · refine ⟨(x+1,y),diag_in _ _ _ ?_ (by omega),Or.inr ?_⟩
      · have hx : (x+1)/3=x/3+1 := by omega
        rw [hx]; exact hl
      · simp [adjacent]
    by_cases hr : (x/3,y/3+1)∈H
    · refine ⟨(x,y+1),diag_in _ _ _ ?_ (by omega),Or.inr ?_⟩
      · have hy : (y+1)/3=y/3+1 := by omega
        rw [hy]; exact hr
      · simp [adjacent]
    exact ⟨(x,y),(coverMask_mem _ _ _).mpr ⟨h.1,Or.inr (Or.inr ⟨h22.1,h22.2,hl,hr⟩)⟩,Or.inl rfl⟩
  · exact ⟨(x,y),diag_in _ _ _ h.1 hd,Or.inl rfl⟩
  · refine ⟨(x,y+1),diag_in _ _ _ ?_ (by omega),Or.inr ?_⟩
    · have hy : (y+1)/3=y/3 := by omega
      rw [hy]; exact h.1
    · simp [adjacent]
  · refine ⟨(x-1,y),diag_in _ _ _ ?_ (by omega),Or.inr ?_⟩
    · have hx : (x-1)/3=x/3 := by omega
      rw [hx]; exact h.1
    · simp [adjacent]
  · refine ⟨(x,y-1),diag_in _ _ _ ?_ (by omega),Or.inr ?_⟩
    · have hy : (y-1)/3=y/3 := by omega
      rw [hy]; exact h.1
    · simp [adjacent]
  · refine ⟨(x+1,y),diag_in _ _ _ ?_ (by omega),Or.inr ?_⟩
    · have hx : (x+1)/3=x/3 := by omega
      rw [hx]; exact h.1
    · simp [adjacent]

theorem no_right (H : Finset Cell) (x y : Int) (hp : (x,y)∈coverMask H)
    (hq : (x+1,y)∈coverMask H) : False := by
  have hp := (coverMask_mem H x y).mp hp
  have hq := (coverMask_mem H (x+1) y).mp hq
  have hr : x%3=2 ∧ (x+1)%3=0 := by omega
  have hd : (x+1)/3=x/3+1 := by omega
  by_cases hy : y%3=0
  · have hn : ((x+1)/3-1,y/3)∉H := by
      rcases hq.2 with a|b|c
      · omega
      · exact b.2.2.1
      · omega
    apply hn
    have eq : (x+1)/3-1=x/3 := by omega
    rw [eq]
    exact hp.1
  · have hn : (x/3+1,y/3)∉H := by
      rcases hp.2 with a|b|c
      · omega
      · omega
      · exact c.2.2.1
    apply hn
    rw [←hd]
    exact hq.1

theorem no_up (H : Finset Cell) (x y : Int) (hp : (x,y)∈coverMask H)
    (hq : (x,y+1)∈coverMask H) : False := by
  have hp := (coverMask_mem H x y).mp hp
  have hq := (coverMask_mem H x (y+1)).mp hq
  have hr : y%3=2 ∧ (y+1)%3=0 := by omega
  have hd : (y+1)/3=y/3+1 := by omega
  by_cases hx : x%3=0
  · have hn : (x/3,(y+1)/3-1)∉H := by
      rcases hq.2 with a|b|c
      · omega
      · exact b.2.2.2
      · omega
    apply hn
    have eq : (y+1)/3-1=y/3 := by omega
    rw [eq]
    exact hp.1
  · have hn : (x/3,y/3+1)∉H := by
      rcases hp.2 with a|b|c
      · omega
      · omega
      · exact c.2.2.2
    apply hn
    rw [←hd]
    exact hq.1

theorem coverMask_independent (H : Finset Cell) : independent (coverMask H) := by
  rintro ⟨x,y⟩ hp ⟨u,v⟩ hq ha
  change (y=v ∧ (x+1=u ∨ u+1=x)) ∨ (x=u ∧ (y+1=v ∨ v+1=y)) at ha
  rcases ha with ⟨h,he|he⟩|⟨h,he|he⟩
  · subst v; subst u; exact no_right H x y hp hq
  · subst v; subst x; exact no_right H u y hq hp
  · subst u; subst v; exact no_up H x y hp hq
  · subst u; subst y; exact no_up H x v hq hp

theorem arbitrary_upper (H : Finset Cell) :
    ∃ D : Finset Cell, D⊆block H ∧ dominatesMask H D ∧ independent D ∧
      D.card=2*H.card+(sources H).card+(sinks H).card :=
  ⟨coverMask H,coverMask_subset H,coverMask_dominates H,coverMask_independent H,coverMask_card H⟩

def maskPorts (H : Finset Cell) := layer H portOffsets

theorem port_offsets_bounded : boundedOffsets portOffsets := by
  rintro ⟨x,y⟩ hp
  simp [portOffsets,Prod.mk.injEq] at hp
  omega

theorem maskPorts_card (H : Finset Cell) : (maskPorts H).card=4*H.card := by
  rw [maskPorts,layer_card _ _ port_offsets_bounded]
  have hc : portOffsets.card=4 := by decide
  rw [hc]
  omega

theorem maskPorts_mem (H : Finset Cell) (x y : Int) :
    (x,y)∈maskPorts H ↔ (x/3,y/3)∈H ∧ portResid x y := by
  rw [maskPorts,layer_mem _ _ port_offsets_bounded]
  simp only [portOffsets,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,portResid]
  constructor
  · intro h
    exact ⟨h.1,by have hh:=h.2; omega⟩
  · intro h
    exact ⟨h.1,by have hh:=h.2; omega⟩

theorem maskPorts_subset (H : Finset Cell) : maskPorts H⊆block H := by
  rintro ⟨x,y⟩ hp
  have hh := (maskPorts_mem H x y).mp hp
  exact (block_mem H x y).mpr ⟨hh.1,by have hr:=hh.2; unfold portResid at hr; omega⟩

/-- Local residue lemma independent of the coarse mask. -/
theorem residue_pair (x y : Int) (hv : ¬(x%3=1 ∧ y%3=1)) :
    ∃ a b : Cell, ∀ u v : Int, portResid u v → hit (u,v) (x,y) → (u,v)=a ∨ (u,v)=b := by
  have cases : (x%3=0 ∧ y%3=0) ∨ (x%3=2 ∧ y%3=0) ∨
    (x%3=0 ∧ y%3=2) ∨ (x%3=2 ∧ y%3=2) ∨
    (x%3=1 ∧ y%3=0) ∨ (x%3=2 ∧ y%3=1) ∨
    (x%3=1 ∧ y%3=2) ∨ (x%3=0 ∧ y%3=1) := by omega
  rcases cases with hc|hc|hc|hc|hc|hc|hc|hc
  · refine ⟨(x+1,y),(x,y+1),?_⟩
    intro u v hr hh
    unfold portResid at hr
    simp [hit,adjacent,Prod.mk.injEq] at hh ⊢
    omega
  · refine ⟨(x-1,y),(x,y+1),?_⟩
    intro u v hr hh
    unfold portResid at hr
    simp [hit,adjacent,Prod.mk.injEq] at hh ⊢
    omega
  · refine ⟨(x+1,y),(x,y-1),?_⟩
    intro u v hr hh
    unfold portResid at hr
    simp [hit,adjacent,Prod.mk.injEq] at hh ⊢
    omega
  · refine ⟨(x-1,y),(x,y-1),?_⟩
    intro u v hr hh
    unfold portResid at hr
    simp [hit,adjacent,Prod.mk.injEq] at hh ⊢
    omega
  · refine ⟨(x,y),(x,y-1),?_⟩
    intro u v hr hh
    unfold portResid at hr
    simp [hit,adjacent,Prod.mk.injEq] at hh ⊢
    omega
  · refine ⟨(x,y),(x+1,y),?_⟩
    intro u v hr hh
    unfold portResid at hr
    simp [hit,adjacent,Prod.mk.injEq] at hh ⊢
    omega
  · refine ⟨(x,y),(x,y+1),?_⟩
    intro u v hr hh
    unfold portResid at hr
    simp [hit,adjacent,Prod.mk.injEq] at hh ⊢
    omega
  · refine ⟨(x,y),(x-1,y),?_⟩
    intro u v hr hh
    unfold portResid at hr
    simp [hit,adjacent,Prod.mk.injEq] at hh ⊢
    omega

noncomputable def maskPortNeighbors (H : Finset Cell) (q : Cell) : Finset Cell := by
  classical
  exact (maskPorts H).filter (fun p => hit p q)

theorem mask_degree_le_two (H : Finset Cell) (q : Cell) (hq : q∈block H) :
    (maskPortNeighbors H q).card≤2 := by
  classical
  obtain ⟨x,y⟩:=q
  obtain ⟨a,b,h⟩ := residue_pair x y ((block_mem H x y).mp hq).2
  have hs : maskPortNeighbors H (x,y) ⊆ {a,b} := by
    rintro ⟨u,v⟩ hp
    have hh := Finset.mem_filter.mp hp
    simpa using h u v ((maskPorts_mem H u v).mp hh.1).2 hh.2
  calc
    _ ≤ ({a,b}:Finset Cell).card := Finset.card_le_card hs
    _ ≤ 2 := by
      by_cases he : a=b
      · simp [he]
      · have hn : a ∉ ({b}:Finset Cell) := by simpa using he
        rw [Finset.card_insert_of_notMem hn]
        simp

noncomputable def maskDefect (H D : Finset Cell) : Nat :=
  ∑ q ∈ D, (2-(maskPortNeighbors H q).card)

noncomputable def maskSurplus (H D : Finset Cell) : Nat :=
  ∑ p ∈ maskPorts H, ((hitNeighbors D p).card-1)

theorem mask_incidence (H D : Finset Cell) :
    (∑ p ∈ maskPorts H, (hitNeighbors D p).card) =
    (∑ q ∈ D, (maskPortNeighbors H q).card) := by
  classical
  simp only [hitNeighbors,maskPortNeighbors,card_filter_indicator]
  exact Finset.sum_comm

theorem mask_hit_pos (H D : Finset Cell) (hd : dominatesMask H D)
    (p : Cell) (hp : p∈maskPorts H) : 1≤(hitNeighbors D p).card := by
  obtain ⟨q,hq,hh⟩ := hd p (maskPorts_subset H hp)
  have hn : q∈hitNeighbors D p := (hitNeighbors_mem _ _ _).mpr ⟨hq,hh⟩
  have hpos := Finset.card_pos.mpr ⟨q,hn⟩
  omega

theorem mask_budget (H D : Finset Cell) (hs : D⊆block H) (hd : dominatesMask H D) :
    2*D.card=4*H.card+maskDefect H D+maskSurplus H D := by
  have upper : (∑ q ∈ D, (maskPortNeighbors H q).card)+maskDefect H D=2*D.card := by
    unfold maskDefect
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ q ∈ D, (2:Nat) := by
        apply Finset.sum_congr rfl
        intro q hq
        have hh := mask_degree_le_two H q (hs hq)
        omega
      _ = _ := by simp [Nat.mul_comm]
  have lower : (maskPorts H).card+maskSurplus H D=(∑ p ∈ maskPorts H, (hitNeighbors D p).card) := by
    unfold maskSurplus
    calc
      _ = (∑ p ∈ maskPorts H, (1:Nat)) + (∑ p ∈ maskPorts H, ((hitNeighbors D p).card-1)) := by simp
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p hp
        have hh := mask_hit_pos H D hd p hp
        omega
  rw [mask_incidence,maskPorts_card] at lower
  omega

theorem arbitrary_lower (H D : Finset Cell) (hs : D⊆block H) (hd : dominatesMask H D) :
    2*H.card≤D.card := by
  have hh := mask_budget H D hs hd
  omega

/-- A full rectangular coarse frame. Internal blocks are otherwise arbitrary. -/
structure Frame (H : Finset Cell) (w h : Nat) : Prop where
  wide : 3≤w
  tall : 3≤h
  bounded : ∀ x y : Int, (x,y)∈H → 0≤x ∧ x<(w:Int) ∧ 0≤y ∧ y<(h:Int)
  border : ∀ x y : Int, 0≤x → x<(w:Int) → 0≤y → y<(h:Int) →
    (x=0 ∨ x=(w:Int)-1 ∨ y=0 ∨ y=(h:Int)-1) → (x,y)∈H

theorem frame_bounds (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (x y : Int) (hp : (x,y)∈block H) :
    0≤x ∧ x<3*(w:Int) ∧ 0≤y ∧ y<3*(h:Int) := by
  have hb := F.bounded _ _ ((block_mem H x y).mp hp).1
  omega

def edgeLen (s : Side) (w h : Nat) : Nat :=
  match s with
  | .top | .bottom => w
  | .left | .right => h

def framePoint (s : Side) (X Y : Int) (p : Cell) : Cell :=
  match s with
  | .top => p
  | .bottom => (p.1,Y-1-p.2)
  | .left => (p.2,p.1)
  | .right => (X-1-p.2,p.1)

def unframe (s : Side) (X Y : Int) (p : Cell) : Cell :=
  match s with
  | .top => p
  | .bottom => (p.1,Y-1-p.2)
  | .left => (p.2,p.1)
  | .right => (p.2,X-1-p.1)

theorem frame_unframe (s : Side) (X Y : Int) (p : Cell) :
    framePoint s X Y (unframe s X Y p)=p := by
  rcases p with ⟨x,y⟩
  cases s <;> simp [framePoint,unframe]

theorem unframe_frame (s : Side) (X Y : Int) (p : Cell) :
    unframe s X Y (framePoint s X Y p)=p := by
  rcases p with ⟨x,y⟩
  cases s <;> simp [framePoint,unframe]

theorem frame_hit (s : Side) (X Y : Int) (p q : Cell) :
    hit (framePoint s X Y p) (framePoint s X Y q) ↔ hit p q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  cases s <;> simp [framePoint,hit,adjacent,Prod.mk.injEq] <;> omega

def edgeSet (s : Side) (X Y : Int) (D : Finset Cell) :=
  D.image (unframe s X Y)

theorem edge_mem (s : Side) (X Y : Int) (D : Finset Cell) (p : Cell) :
    p∈edgeSet s X Y D ↔ framePoint s X Y p∈D := by
  unfold edgeSet
  constructor
  · intro h
    obtain ⟨q,hq,he⟩:=Finset.mem_image.mp h
    rw [←he,frame_unframe]
    exact hq
  · intro h
    exact Finset.mem_image.mpr ⟨framePoint s X Y p,h,unframe_frame _ _ _ _⟩

theorem band_parent (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (s : Side) (u v : Int) (hu : 0≤u ∧ u<3*(edgeLen s w h:Int))
    (hv : 0≤v ∧ v<3) :
    ((framePoint s (3*(w:Int)) (3*(h:Int)) (u,v)).1/3,
     (framePoint s (3*(w:Int)) (3*(h:Int)) (u,v)).2/3)∈H := by
  cases s <;> simp [edgeLen,framePoint] at hu ⊢ <;>
    apply F.border <;> have hw:=F.wide <;> have hh:=F.tall <;> omega

theorem band_port (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (s : Side) (u v : Int) (hu : 0≤u ∧ u<3*(edgeLen s w h:Int))
    (hv : 0≤v ∧ v<3) (hr : portResid u v) :
    framePoint s (3*(w:Int)) (3*(h:Int)) (u,v)∈maskPorts H := by
  have hp := band_parent H w h F s u v hu hv
  cases s <;> simp [framePoint] at hp ⊢ <;>
    apply (maskPorts_mem _ _ _).mpr <;> refine ⟨hp,?_⟩ <;>
    unfold portResid at hr ⊢ <;> omega

theorem band_row (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (s : Side) (u : Int) (hu : 0≤u ∧ u<3*(edgeLen s w h:Int)) :
    framePoint s (3*(w:Int)) (3*(h:Int)) (u,0)∈block H := by
  have hp := band_parent H w h F s u 0 hu (by omega)
  cases s <;> simp [framePoint] at hp ⊢ <;>
    apply (block_mem _ _ _).mpr <;> exact ⟨hp,by omega⟩

theorem edge_bounds (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hs : D⊆block H) (s : Side) (u v : Int)
    (hp : (u,v)∈edgeSet s (3*(w:Int)) (3*(h:Int)) D) :
    0≤u ∧ u<3*(edgeLen s w h:Int) ∧ 0≤v := by
  have hm := hs ((edge_mem _ _ _ _ _).mp hp)
  cases s <;> simp [framePoint,edgeLen] at hm ⊢ <;>
    have hb := frame_bounds H w h F _ _ hm <;> omega

theorem edge_row_hits (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hs : D⊆block H) (hd : dominatesMask H D) (s : Side) (x : Int)
    (hx : 0≤x) (hlim : x<3*(edgeLen s w h:Int)) :
    let E := edgeSet s (3*(w:Int)) (3*(h:Int)) D
    (x,0)∈E ∨ (x-1,0)∈E ∨ (x+1,0)∈E ∨ (x,1)∈E := by
  dsimp
  obtain ⟨q,hq,hh⟩ := hd _ (band_row H w h F s x ⟨hx,hlim⟩)
  let t := unframe s (3*(w:Int)) (3*(h:Int)) q
  have ht : t∈edgeSet s (3*(w:Int)) (3*(h:Int)) D := by
    exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
  have hc : hit (x,0) t := by
    apply (frame_hit s (3*(w:Int)) (3*(h:Int)) (x,0) t).mp
    simpa [t,frame_unframe] using hh
  obtain ⟨u,v⟩:=t
  have hb := edge_bounds H D w h F hs s u v ht
  simp only [hit,adjacent,Prod.mk.injEq] at hc
  have cases : (u=x ∧ v=0) ∨ (u=x-1 ∧ v=0) ∨ (u=x+1 ∧ v=0) ∨ (u=x ∧ v=1) := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ht
  · exact Or.inr (Or.inl ht)
  · exact Or.inr (Or.inr (Or.inl ht))
  · exact Or.inr (Or.inr (Or.inr ht))

theorem edge_no_center (H D : Finset Cell) (w h : Nat) (hs : D⊆block H)
    (s : Side) (i : Nat) :
    (3*(i:Int)+1,1)∉edgeSet s (3*(w:Int)) (3*(h:Int)) D := by
  intro hp
  have hm := hs ((edge_mem _ _ _ _ _).mp hp)
  cases s <;> simp [framePoint] at hm <;>
    have hv := (block_mem _ _ _).mp hm <;> omega

theorem edge_unique (s : Side) (X Y : Int) (D : Finset Cell) (p : Cell) :
    uniqueHit D (framePoint s X Y p) → uniqueHit (edgeSet s X Y D) p := by
  intro hu q hq r hr hq' hr'
  have he := hu _ ((edge_mem _ _ _ _ _).mp hq) _ ((edge_mem _ _ _ _ _).mp hr)
    ((frame_hit _ _ _ _ _).mpr hq') ((frame_hit _ _ _ _ _).mpr hr')
  have h := congrArg (unframe s X Y) he
  simpa [unframe_frame] using h

/-- Boundary transition proof uses only local row hypotheses, no self-similarity. -/
theorem generic_top_obstruction (L : Nat) (D : Finset Cell) (hL : 0<L)
    (bound : ∀ p∈D, 0≤p.1 ∧ p.1<3*(L:Int))
    (row : ∀ x : Int, 0≤x → x<3*(L:Int) →
      (x,0)∈D ∨ (x-1,0)∈D ∨ (x+1,0)∈D ∨ (x,1)∈D)
    (noCenter : ∀ i : Nat, (3*(i:Int)+1,1)∉D)
    (noTop : ∀ i<L, tc i∉D)
    (noEndL : (0,1)∉D) (noEndR : (3*(L:Int)-1,1)∉D)
    (uniqueTop : ∀ i<L, uniqueHit D (tc i))
    (uniqueInterface : ∀ i, i+1<L → uniqueHit D (3*(i:Int)+2,1)) : False := by
  have each : ∀ i<L, lc i∈D ∨ rc i∈D := by
    intro i hi
    have hh := row (3*(i:Int)+1) (by omega) (by omega)
    rcases hh with a|b|c|d
    · exact False.elim (noTop i hi a)
    · left
      have eq : (3*(i:Int)+1-1, (0:Int))=lc i := by simp [lc]
      rw [eq] at b
      exact b
    · exact Or.inr c
    · exact False.elim (noCenter i d)
  have excl : ∀ i<L, lc i∈D → rc i∉D := by
    intro i hi hl hr
    have he := uniqueTop i hi (lc i) hl (rc i) hr
      (by simp [hit,adjacent,lc,tc]) (by simp [hit,adjacent,rc,tc]; omega)
    have hx := congrArg Prod.fst he
    simp [lc,rc] at hx
  have start : lc 0∈D := by
    have hh := row 0 (by omega) (by omega)
    rcases hh with a|b|c|d
    · exact a
    · have hb := bound _ b
      dsimp at hb
      omega
    · exact False.elim (noTop 0 hL (by simpa [tc] using c))
    · exact False.elim (noEndL d)
  have step : ∀ i, i+1<L → lc i∈D → lc (i+1)∈D := by
    intro i hi hl
    by_contra hn
    have hr := excl i (by omega) hl
    have ta := noTop i (by omega)
    have tb := noTop (i+1) hi
    have rowa := row (3*(i:Int)+2) (by omega) (by omega)
    have rowb := row (3*((i+1:Nat):Int)) (by omega) (by omega)
    have eq1 : (3*(i:Int)+2-1,(0:Int))=tc i := by simp [tc]; omega
    have eq2 : (3*(i:Int)+2+1,(0:Int))=lc (i+1) := by simp [lc]; omega
    have eq3 : (3*((i+1:Nat):Int)-1,(0:Int))=rc i := by simp [rc]; omega
    have eq4 : (3*((i+1:Nat):Int)+1,(0:Int))=tc (i+1) := rfl
    rw [eq1,eq2] at rowa
    rw [eq3,eq4] at rowb
    have pa : (3*(i:Int)+2,1)∈D := rowa.resolve_left hr |>.resolve_left ta |>.resolve_left hn
    have pb : (3*((i+1:Nat):Int),1)∈D := rowb.resolve_left hn |>.resolve_left hr |>.resolve_left tb
    have he := uniqueInterface i hi _ pa _ pb (Or.inl rfl)
      (by simp [hit,adjacent]; omega)
    have hx := congrArg Prod.fst he
    dsimp at hx
    omega
  have allLeft : ∀ i<L, lc i∈D := by
    intro i
    induction i with
    | zero => intro _; exact start
    | succ i ih =>
      intro hi
      exact step i hi (ih (by omega))
  have lastEq : (3*(L:Int)-1,(0:Int))=rc (L-1) := by
    simp [rc]; omega
  have lastMid : (3*(L:Int)-1-1,(0:Int))=tc (L-1) := by
    simp [tc]; omega
  have last : rc (L-1)∈D := by
    have hh := row (3*(L:Int)-1) (by omega) (by omega)
    rcases hh with a|b|c|d
    · rwa [lastEq] at a
    · rw [lastMid] at b
      exact False.elim (noTop (L-1) (by omega) b)
    · have hb := bound _ c
      dsimp at hb
      omega
    · exact False.elim (noEndR d)
  exact excl (L-1) (by omega) (allLeft _ (by omega)) last

def frameA (s : Side) (w h : Nat) (p : Cell) : Prop :=
  topA (3*(edgeLen s w h:Int)) (unframe s (3*(w:Int)) (3*(h:Int)) p)
def frameE (s : Side) (w h : Nat) (p : Cell) : Prop :=
  topE (3*(edgeLen s w h:Int)) (unframe s (3*(w:Int)) (3*(h:Int)) p)

theorem frame_witness (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hs : D⊆block H) (hd : dominatesMask H D) (s : Side) :
    (∃ p∈D, frameA s w h p) ∨ ∃ p∈maskPorts H, frameE s w h p ∧ ¬uniqueHit D p := by
  classical
  let L := edgeLen s w h
  let X : Int := 3*(w:Int)
  let Y : Int := 3*(h:Int)
  let E := edgeSet s X Y D
  have hL : 0<L := by cases s <;> simp [L,edgeLen] <;> have hw:=F.wide <;> have hh:=F.tall <;> omega
  by_contra hn
  have noA : ∀ p∈E, ¬topA (3*(L:Int)) p := by
    intro p hp ha
    apply hn
    left
    exact ⟨framePoint s X Y p,(edge_mem _ _ _ _ _).mp hp,by simpa [frameA,L,X,Y,unframe_frame] using ha⟩
  have noE : ∀ u v : Int, 0≤u → u<3*(L:Int) → 0≤v → v<3 →
      portResid u v → topE (3*(L:Int)) (u,v) → uniqueHit E (u,v) := by
    intro u v hu hl hv hv' hr he
    apply edge_unique
    by_contra hh
    apply hn
    right
    refine ⟨framePoint s X Y (u,v),band_port H w h F s u v ⟨hu,hl⟩ ⟨hv,hv'⟩ hr,?_,hh⟩
    simpa [frameE,L,X,Y,unframe_frame] using he
  apply generic_top_obstruction L E hL
  · rintro ⟨u,v⟩ hp
    have hh := edge_bounds H D w h F hs s u v hp
    exact ⟨hh.1,hh.2.1⟩
  · exact edge_row_hits H D w h F hs hd s
  · exact edge_no_center H D w h hs s
  · intro i hi hp
    exact noA _ hp (by simp [topA,tc] <;> omega)
  · intro hp
    exact noA _ hp (by simp [topA])
  · intro hp
    exact noA _ hp (by simp [topA])
  · intro i hi
    exact noE (3*(i:Int)+1) 0 (by omega) (by omega) (by omega) (by omega)
      (by unfold portResid; omega) (by simp [topE] <;> omega)
  · intro i hi
    exact noE (3*(i:Int)+2) 1 (by omega) (by omega) (by omega) (by omega)
      (by unfold portResid; omega) (by simp [topE]; omega)

noncomputable def fa (s : Side) (w h : Nat) (p : Cell) : Nat := by
  classical
  exact if frameA s w h p then 1 else 0

noncomputable def fe (s : Side) (w h : Nat) (D : Finset Cell) (p : Cell) : Nat := by
  classical
  exact if frameE s w h p then (hitNeighbors D p).card-1 else 0

noncomputable def faScore (w h : Nat) (p : Cell) : Nat :=
  fa .top w h p+fa .bottom w h p+fa .left w h p+fa .right w h p

noncomputable def feScore (w h : Nat) (D : Finset Cell) (p : Cell) : Nat :=
  fe .top w h D p+fe .bottom w h D p+fe .left w h D p+fe .right w h D p

theorem faScore_le_two (w h : Nat) (hw : 3≤w) (hh : 3≤h) (x y : Int) :
    faScore w h (x,y)≤2 := by
  classical
  by_cases ht : frameA .top w h (x,y) <;>
    by_cases hb : frameA .bottom w h (x,y) <;>
    by_cases hl : frameA .left w h (x,y) <;>
    by_cases hr : frameA .right w h (x,y) <;>
    simp [faScore,fa,ht,hb,hl,hr] <;>
    simp [frameA,topA,unframe,edgeLen,Prod.mk.injEq] at ht hb hl hr <;> omega

theorem feScore_le_surplus (w h : Nat) (hw : 3≤w) (hh : 3≤h) (D : Finset Cell) (x y : Int) :
    feScore w h D (x,y)≤(hitNeighbors D (x,y)).card-1 := by
  classical
  by_cases ht : frameE .top w h (x,y) <;>
    by_cases hb : frameE .bottom w h (x,y) <;>
    by_cases hl : frameE .left w h (x,y) <;>
    by_cases hr : frameE .right w h (x,y) <;>
    simp [feScore,fe,ht,hb,hl,hr] <;>
    simp [frameE,topE,unframe,edgeLen,Prod.mk.injEq] at ht hb hl hr <;> omega

theorem frameA_outer (s : Side) (w h : Nat) (x y : Int)
    (ha : frameA s w h (x,y)) :
    (x=0 ∧ y%3=1) ∨ (x=3*(w:Int)-1 ∧ y%3=1) ∨
      (y=0 ∧ x%3=1) ∨ (y=3*(h:Int)-1 ∧ x%3=1) := by
  cases s <;> simp [frameA,topA,unframe,edgeLen,Prod.mk.injEq] at ha <;> omega

theorem frame_outer_degree (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (x y : Int) (hp : (x,y)∈block H)
    (ho : (x=0 ∧ y%3=1) ∨ (x=3*(w:Int)-1 ∧ y%3=1) ∨
      (y=0 ∧ x%3=1) ∨ (y=3*(h:Int)-1 ∧ x%3=1)) :
    (maskPortNeighbors H (x,y)).card=1 := by
  classical
  have hv := (block_mem H x y).mp hp
  have hport : (x,y)∈maskPorts H := (maskPorts_mem H x y).mpr ⟨hv.1,by unfold portResid; omega⟩
  have he : maskPortNeighbors H (x,y)={(x,y)} := by
    ext p
    constructor
    · intro hm
      rcases p with ⟨u,v⟩
      have hh := Finset.mem_filter.mp hm
      have hr := ((maskPorts_mem H u v).mp hh.1).2
      have hb := frame_bounds H w h F _ _ (maskPorts_subset H hh.1)
      have ht := hh.2
      unfold portResid at hr
      simp [hit,adjacent,Prod.mk.injEq] at ht
      simp [Prod.mk.injEq]
      omega
    · intro hm
      rw [Finset.mem_singleton.mp hm]
      exact Finset.mem_filter.mpr ⟨hport,Or.inl rfl⟩
  rw [he]
  simp

theorem frameA_degree (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (s : Side) (p : Cell) (hp : p∈block H) (ha : frameA s w h p) :
    (maskPortNeighbors H p).card=1 := by
  rcases p with ⟨x,y⟩
  exact frame_outer_degree H w h F x y hp (frameA_outer s w h x y ha)

theorem faScore_le_defect (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (p : Cell) (hp : p∈block H) :
    faScore w h p≤2*(2-(maskPortNeighbors H p).card) := by
  classical
  rcases p with ⟨x,y⟩
  have hle := faScore_le_two w h F.wide F.tall x y
  by_cases ht : frameA .top w h (x,y)
  · rw [frameA_degree H w h F _ _ hp ht]; omega
  by_cases hb : frameA .bottom w h (x,y)
  · rw [frameA_degree H w h F _ _ hp hb]; omega
  by_cases hl : frameA .left w h (x,y)
  · rw [frameA_degree H w h F _ _ hp hl]; omega
  by_cases hr : frameA .right w h (x,y)
  · rw [frameA_degree H w h F _ _ hp hr]; omega
  simp [faScore,fa,ht,hb,hl,hr]

theorem frame_side_sum (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hs : D⊆block H) (hd : dominatesMask H D) (s : Side) :
    1≤(∑ q ∈ D, fa s w h q)+(∑ p ∈ maskPorts H, fe s w h D p) := by
  classical
  rcases frame_witness H D w h F hs hd s with h|h
  · obtain ⟨p,hp,ha⟩:=h
    have hh := Finset.single_le_sum (f := fa s w h) (fun b _ => Nat.zero_le _) hp
    have he : fa s w h p=1 := by simp [fa,ha]
    omega
  · obtain ⟨p,hp,he,hu⟩:=h
    have hh := Finset.single_le_sum (f := fe s w h D) (fun b _ => Nat.zero_le _) hp
    have hc : ¬ (hitNeighbors D p).card≤1 := fun h => hu (unique_of_small D p h)
    have hf : fe s w h D p=(hitNeighbors D p).card-1 := by simp [fe,he]
    omega

theorem frame_budget (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hs : D⊆block H) (hd : dominatesMask H D) :
    4≤2*maskDefect H D+maskSurplus H D := by
  have ht := frame_side_sum H D w h F hs hd .top
  have hb := frame_side_sum H D w h F hs hd .bottom
  have hl := frame_side_sum H D w h F hs hd .left
  have hr := frame_side_sum H D w h F hs hd .right
  have hA : (∑ q ∈ D, faScore w h q)≤maskDefect H D+maskDefect H D := by
    unfold maskDefect
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro q hq
    have hh := faScore_le_defect H w h F q (hs hq)
    omega
  have hE : (∑ p ∈ maskPorts H, feScore w h D p)≤maskSurplus H D := by
    unfold maskSurplus
    apply Finset.sum_le_sum
    rintro ⟨x,y⟩ _
    exact feScore_le_surplus w h F.wide F.tall D x y
  simp only [faScore,Finset.sum_add_distrib] at hA
  simp only [feScore,Finset.sum_add_distrib] at hE
  omega

theorem frame_lower (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hs : D⊆block H) (hd : dominatesMask H D) :
    2*H.card+1≤D.card := by
  have h1 := mask_budget H D hs hd
  have h2 := frame_budget H D w h F hs hd
  omega

theorem frame_small_budget (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hs : D⊆block H) (hd : dominatesMask H D) (hsmall : D.card≤2*H.card+1) :
    maskDefect H D=2 ∧ maskSurplus H D=0 := by
  have h1 := mask_budget H D hs hd
  have h2 := frame_budget H D w h F hs hd
  omega

theorem frame_selected (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hs : D⊆block H) (hd : dominatesMask H D) (hE : maskSurplus H D=0) (s : Side) :
    ∃ p∈D, frameA s w h p := by
  rcases frame_witness H D w h F hs hd s with h|h
  · exact h
  · obtain ⟨p,hp,_,hu⟩:=h
    have hh : (hitNeighbors D p).card-1≤maskSurplus H D := by
      unfold maskSurplus
      exact Finset.single_le_sum (f := fun p => (hitNeighbors D p).card-1) (fun b _ => Nat.zero_le _) hp
    exact False.elim (hu (unique_of_small D p (by omega)))

theorem mask_three_defects (H D : Finset Cell) (q r t : Cell)
    (hq : q∈D) (hr : r∈D) (ht : t∈D)
    (hqr : q≠r) (hqt : q≠t) (hrt : r≠t)
    (dq : (maskPortNeighbors H q).card=1) (dr : (maskPortNeighbors H r).card=1)
    (dt : (maskPortNeighbors H t).card=1) (hA : maskDefect H D=2) : False := by
  classical
  have hsub : ({q,r,t}:Finset Cell)⊆D := by
    intro p hp
    simp at hp
    rcases hp with h|h|h
    · simpa [h] using hq
    · simpa [h] using hr
    · simpa [h] using ht
  have hle : (∑ x ∈ ({q,r,t}:Finset Cell), (2-(maskPortNeighbors H x).card)) ≤ maskDefect H D := by
    unfold maskDefect
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le _)
  have hnq : q∉({r,t}:Finset Cell) := by simp [hqr,hqt]
  have hnr : r∉({t}:Finset Cell) := by simpa using hrt
  rw [Finset.sum_insert hnq,Finset.sum_insert hnr,Finset.sum_singleton,dq,dr,dt] at hle
  omega

theorem mask_closed_hits (H D : Finset Cell) (hd : dominatesMask H D)
    (x y : Int) (hp : (x,y)∈block H) :
    (x,y)∈D ∨ (x-1,y)∈D ∨ (x+1,y)∈D ∨ (x,y-1)∈D ∨ (x,y+1)∈D := by
  obtain ⟨⟨u,v⟩,hq,hh⟩ := hd _ hp
  simp only [hit,adjacent,Prod.mk.injEq] at hh
  have hc : (u=x ∧ v=y) ∨ (u=x-1 ∧ v=y) ∨ (u=x+1 ∧ v=y) ∨
      (u=x ∧ v=y-1) ∨ (u=x ∧ v=y+1) := by omega
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl hq
  · exact Or.inr (Or.inl hq)
  · exact Or.inr (Or.inr (Or.inl hq))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hq)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hq)))

theorem mask_hole_port_degree (H : Finset Cell) (hhole : ((1,1):Cell)∉H)
    (hp : ((2,4):Cell)∈block H) : (maskPortNeighbors H (2,4)).card=1 := by
  classical
  have hv := (block_mem H 2 4).mp hp
  have hport : ((2,4):Cell)∈maskPorts H := (maskPorts_mem H 2 4).mpr ⟨hv.1,by simp [portResid]⟩
  have he : maskPortNeighbors H (2,4)={(2,4)} := by
    ext p
    constructor
    · intro hh
      rcases p with ⟨u,v⟩
      have hx := Finset.mem_filter.mp hh
      have hv := (maskPorts_mem H u v).mp hx.1
      have hr := hv.2
      have ht := hx.2
      unfold portResid at hr
      simp [hit,adjacent,Prod.mk.injEq] at ht
      have hc : (u=2 ∧ v=4) ∨ (u=3 ∧ v=4) := by omega
      rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp
      · exact False.elim (hhole (by simpa using hv.1))
    · intro hh
      rw [Finset.mem_singleton.mp hh]
      exact Finset.mem_filter.mpr ⟨hport,Or.inl rfl⟩
  rw [he]
  simp

/-- Exact local obstruction; relies only on two existing coarse blocks and the
    missing diagonal coarse block, not on the other interior cells. -/
theorem mask_local_corner (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hsub : D⊆block H) (hdom : dominatesMask H D)
    (holeBlock : ((1,1):Cell)∉H)
    (hu : ∀ p∈maskPorts H, uniqueHit D p)
    (west : (0,1)∈D) (north : (1,0)∉D)
    (westNext : (0,4)∉D) (eastNext : (2,4)∉D) : False := by
  have p0 : ((0,0):Cell)∈H := F.border 0 0 (by omega) (by have hw:=F.wide; omega)
      (by omega) (by have hh:=F.tall; omega) (Or.inl rfl)
  have p1 : ((0,1):Cell)∈H := F.border 0 1 (by omega) (by have hw:=F.wide; omega)
      (by omega) (by have hh:=F.tall; omega) (Or.inl rfl)
  have pW : ((0,1):Cell)∈maskPorts H := (maskPorts_mem H 0 1).mpr ⟨by simpa using p0,by simp [portResid]⟩
  have pN : ((1,0):Cell)∈maskPorts H := (maskPorts_mem H 1 0).mpr ⟨by simpa using p0,by simp [portResid]⟩
  have pE : ((2,1):Cell)∈maskPorts H := (maskPorts_mem H 2 1).mpr ⟨by simpa using p0,by simp [portResid]⟩
  have pS : ((1,2):Cell)∈maskPorts H := (maskPorts_mem H 1 2).mpr ⟨by simpa using p0,by simp [portResid]⟩
  have pnN : ((1,3):Cell)∈maskPorts H := (maskPorts_mem H 1 3).mpr ⟨by simpa using p1,by simp [portResid]⟩
  have pnW : ((0,4):Cell)∈maskPorts H := (maskPorts_mem H 0 4).mpr ⟨by simpa using p1,by simp [portResid]⟩
  have pnE : ((2,4):Cell)∈maskPorts H := (maskPorts_mem H 2 4).mpr ⟨by simpa using p1,by simp [portResid]⟩
  have pnS : ((1,5):Cell)∈maskPorts H := (maskPorts_mem H 1 5).mpr ⟨by simpa using p1,by simp [portResid]⟩
  have conflict : ∀ p∈maskPorts H, ∀ q∈D, ∀ r∈D, hit p q → hit p r → q≠r → False := by
    intro p hp q hq r hr h1 h2 hne
    exact hne (hu p hp q hq r hr h1 h2)
  have na : (0,0)∉D := by
    intro hh
    exact conflict _ pW _ west _ hh (by simp [hit,adjacent]) (by simp [hit,adjacent]) (by decide)
  have nb : (0,2)∉D := by
    intro hh
    exact conflict _ pW _ west _ hh (by simp [hit,adjacent]) (by simp [hit,adjacent]) (by decide)
  have hole : ∀ x y : Int, x%3=1 → y%3=1 → (x,y)∉D := by
    intro x y hx hy hd
    exact ((block_mem H x y).mp (hsub hd)).2 ⟨hx,hy⟩
  have outside : ∀ x y : Int, x<0 ∨ y<0 → (x,y)∉D := by
    intro x y hneg hd
    have hb := frame_bounds H w h F x y (hsub hd)
    omega
  have hhole : (3,4)∉D := by
    intro hd
    have hv := (block_mem H 3 4).mp (hsub hd)
    exact holeBlock (by simpa using hv.1)
  have hc : (2,0)∈D := by
    have hh := mask_closed_hits H D hdom 1 0 (maskPorts_subset H pN)
    change (1,0)∈D ∨ (0,0)∈D ∨ (2,0)∈D ∨ (1,-1)∈D ∨ (1,1)∈D at hh
    rcases hh with h|h|h|h|h
    · exact False.elim (north h)
    · exact False.elim (na h)
    · exact h
    · exact False.elim (outside 1 (-1) (by omega) h)
    · exact False.elim (hole 1 1 (by decide) (by decide) h)
  have nd : (2,2)∉D := by
    intro hh
    exact conflict _ pE _ hc _ hh (by simp [hit,adjacent]) (by simp [hit,adjacent]) (by decide)
  have cross : (1,2)∈D ∨ (1,3)∈D := by
    have hh := mask_closed_hits H D hdom 1 2 (maskPorts_subset H pS)
    change (1,2)∈D ∨ (0,2)∈D ∨ (2,2)∈D ∨ (1,1)∈D ∨ (1,3)∈D at hh
    rcases hh with h|h|h|h|h
    · exact Or.inl h
    · exact False.elim (nb h)
    · exact False.elim (nd h)
    · exact False.elim (hole 1 1 (by decide) (by decide) h)
    · exact Or.inr h
  have nc1 : (0,3)∉D := by
    intro hh
    rcases cross with h|h
    · exact conflict _ pnN _ h _ hh (by simp [hit,adjacent]) (by simp [hit,adjacent]) (by decide)
    · exact conflict _ pnN _ h _ hh (by simp [hit,adjacent]) (by simp [hit,adjacent]) (by decide)
  have nc2 : (2,3)∉D := by
    intro hh
    rcases cross with h|h
    · exact conflict _ pnN _ h _ hh (by simp [hit,adjacent]) (by simp [hit,adjacent]) (by decide)
    · exact conflict _ pnN _ h _ hh (by simp [hit,adjacent]) (by simp [hit,adjacent]) (by decide)
  have lastW : (0,5)∈D := by
    have hh := mask_closed_hits H D hdom 0 4 (maskPorts_subset H pnW)
    change (0,4)∈D ∨ (-1,4)∈D ∨ (1,4)∈D ∨ (0,3)∈D ∨ (0,5)∈D at hh
    rcases hh with h|h|h|h|h
    · exact False.elim (westNext h)
    · exact False.elim (outside (-1) 4 (by omega) h)
    · exact False.elim (hole 1 4 (by decide) (by decide) h)
    · exact False.elim (nc1 h)
    · exact h
  have lastE : (2,5)∈D := by
    have hh := mask_closed_hits H D hdom 2 4 (maskPorts_subset H pnE)
    change (2,4)∈D ∨ (1,4)∈D ∨ (3,4)∈D ∨ (2,3)∈D ∨ (2,5)∈D at hh
    rcases hh with h|h|h|h|h
    · exact False.elim (eastNext h)
    · exact False.elim (hole 1 4 (by decide) (by decide) h)
    · exact False.elim (hhole h)
    · exact False.elim (nc2 h)
    · exact h
  exact conflict _ pnS _ lastW _ lastE (by simp [hit,adjacent]) (by simp [hit,adjacent]) (by decide)

theorem mask_canonical_impossible (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hsub : D⊆block H) (hdom : dominatesMask H D)
    (hsmall : D.card≤2*H.card+1)
    (holeBlock : ((1,1):Cell)∉H) (west : (0,1)∈D) : False := by
  obtain ⟨hA,hE⟩ := frame_small_budget H D w h F hsub hdom hsmall
  obtain ⟨⟨x,y⟩,hb,hside⟩ := frame_selected H D w h F hsub hdom hE .bottom
  have db := frameA_degree H w h F _ _ (hsub hb) hside
  have dw := frame_outer_degree H w h F 0 1 (hsub west) (by omega)
  have ht := F.tall
  have hbcoord : y=3*(h:Int)-1 ∨ y=3*(h:Int)-2 := by
    simp [frameA,topA,unframe,edgeLen,Prod.mk.injEq] at hside
    omega
  have hwb : ((0,1):Cell)≠(x,y) := by
    intro he
    have hy := congrArg Prod.snd he
    dsimp at hy
    omega
  have noThird : ∀ q∈D, (maskPortNeighbors H q).card=1 → q=(0,1) ∨ q=(x,y) := by
    intro q hq dq
    by_cases hq1 : q=(0,1)
    · exact Or.inl hq1
    by_cases hq2 : q=(x,y)
    · exact Or.inr hq2
    exact False.elim (mask_three_defects H D (0,1) (x,y) q west hb hq hwb
      (Ne.symm hq1) (Ne.symm hq2) dw db dq hA)
  have unique : ∀ p∈maskPorts H, uniqueHit D p := by
    intro p hp
    have h : (hitNeighbors D p).card-1≤maskSurplus H D := by
      unfold maskSurplus
      exact Finset.single_le_sum (f := fun p => (hitNeighbors D p).card-1) (fun b _ => Nat.zero_le _) hp
    exact unique_of_small D p (by omega)
  have north : (1,0)∉D := by
    intro hd
    have dd := frame_outer_degree H w h F 1 0 (hsub hd) (by omega)
    rcases noThird _ hd dd with he|he
    · exact (by decide : ((1,0):Cell)≠(0,1)) he
    · have hy := congrArg Prod.snd he
      dsimp at hy
      omega
  have wn : (0,4)∉D := by
    intro hd
    have dd := frame_outer_degree H w h F 0 4 (hsub hd) (by omega)
    rcases noThird _ hd dd with he|he
    · exact (by decide : ((0,4):Cell)≠(0,1)) he
    · have hy := congrArg Prod.snd he
      dsimp at hy
      omega
  have en : (2,4)∉D := by
    intro hd
    have dd := mask_hole_port_degree H holeBlock (hsub hd)
    rcases noThird _ hd dd with he|he
    · exact (by decide : ((2,4):Cell)≠(0,1)) he
    · have hy := congrArg Prod.snd he
      dsimp at hy
      omega
  exact mask_local_corner H D w h F hsub hdom holeBlock unique west north wn en

/-- Normalize any corner, with optional exchange of axes. Unlike a symmetry
    of a fixed carpet this also transforms the arbitrary coarse mask. -/
def norm (X Y : Int) (fx fy sw : Bool) (p : Cell) : Cell :=
  let a := if fx then X-1-p.1 else p.1
  let b := if fy then Y-1-p.2 else p.2
  if sw then (b,a) else (a,b)

def denorm (X Y : Int) (fx fy sw : Bool) (p : Cell) : Cell :=
  let a := if sw then p.2 else p.1
  let b := if sw then p.1 else p.2
  (if fx then X-1-a else a, if fy then Y-1-b else b)

theorem denorm_norm (X Y : Int) (fx fy sw : Bool) (p : Cell) :
    denorm X Y fx fy sw (norm X Y fx fy sw p)=p := by
  rcases p with ⟨x,y⟩
  cases fx <;> cases fy <;> cases sw <;> simp [norm,denorm]

theorem norm_denorm (X Y : Int) (fx fy sw : Bool) (p : Cell) :
    norm X Y fx fy sw (denorm X Y fx fy sw p)=p := by
  rcases p with ⟨x,y⟩
  cases fx <;> cases fy <;> cases sw <;> simp [norm,denorm]

def normSet (X Y : Int) (fx fy sw : Bool) (H : Finset Cell) :=
  H.image (norm X Y fx fy sw)

theorem norm_mem (X Y : Int) (fx fy sw : Bool) (H : Finset Cell) (p : Cell) :
    p∈normSet X Y fx fy sw H ↔ denorm X Y fx fy sw p∈H := by
  unfold normSet
  constructor
  · intro hp
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hp
    rw [←he,denorm_norm]
    exact hq
  · intro hp
    exact Finset.mem_image.mpr ⟨_,hp,norm_denorm _ _ _ _ _ _⟩

theorem norm_card (X Y : Int) (fx fy sw : Bool) (H : Finset Cell) :
    (normSet X Y fx fy sw H).card=H.card := by
  unfold normSet
  apply Finset.card_image_of_injective
  intro p q he
  have h := congrArg (denorm X Y fx fy sw) he
  simpa [denorm_norm] using h

theorem norm_hit (X Y : Int) (fx fy sw : Bool) (p q : Cell) :
    hit (norm X Y fx fy sw p) (norm X Y fx fy sw q) ↔ hit p q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  cases fx <;> cases fy <;> cases sw <;> simp [norm,hit,adjacent,Prod.mk.injEq] <;> omega

theorem denorm_div (X Y : Int) (fx fy sw : Bool) (x y : Int) :
    denorm X Y fx fy sw (x/3,y/3)=
    ((denorm (3*X) (3*Y) fx fy sw (x,y)).1/3,
     (denorm (3*X) (3*Y) fx fy sw (x,y)).2/3) := by
  cases fx <;> cases fy <;> cases sw <;> simp [denorm,Prod.mk.injEq] <;> omega

theorem denorm_hole (X Y : Int) (fx fy sw : Bool) (x y : Int) :
    (x%3=1 ∧ y%3=1) ↔
    ((denorm (3*X) (3*Y) fx fy sw (x,y)).1%3=1 ∧
     (denorm (3*X) (3*Y) fx fy sw (x,y)).2%3=1) := by
  cases fx <;> cases fy <;> cases sw <;> simp [denorm] <;> omega

theorem norm_block (H : Finset Cell) (X Y : Int) (fx fy sw : Bool) (p : Cell) :
    p∈block (normSet X Y fx fy sw H) ↔ denorm (3*X) (3*Y) fx fy sw p∈block H := by
  rcases p with ⟨x,y⟩
  rw [block_mem,norm_mem,denorm_div]
  have hh := denorm_hole X Y fx fy sw x y
  cases he : denorm (3*X) (3*Y) fx fy sw (x,y) with
  | mk u v =>
    rw [block_mem]
    simp only [he,Prod.fst,Prod.snd] at hh
    exact and_congr_right (fun _ => not_congr hh)

def newW (sw : Bool) (w h : Nat) := if sw then h else w
def newH (sw : Bool) (w h : Nat) := if sw then w else h

theorem norm_frame (H : Finset Cell) (w h : Nat) (F : Frame H w h) (fx fy sw : Bool) :
    Frame (normSet (w:Int) (h:Int) fx fy sw H) (newW sw w h) (newH sw w h) := by
  have hw:=F.wide
  have hh:=F.tall
  constructor
  · cases sw <;> simp [newW] <;> omega
  · cases sw <;> simp [newH] <;> omega
  · intro x y hp
    have hp' := (norm_mem _ _ _ _ _ _ _).mp hp
    cases fx <;> cases fy <;> cases sw <;> simp [denorm,newW,newH] at hp' ⊢ <;>
      have hb := F.bounded _ _ hp' <;> omega
  · intro x y hx hx' hy hy' hb
    apply (norm_mem _ _ _ _ _ _ _).mpr
    cases fx <;> cases fy <;> cases sw <;> simp [denorm,newW,newH] at hx' hy' hb ⊢ <;>
      apply F.border <;> omega

theorem norm_sub (H D : Finset Cell) (X Y : Int) (fx fy sw : Bool) (hs : D⊆block H) :
    normSet (3*X) (3*Y) fx fy sw D ⊆ block (normSet X Y fx fy sw H) := by
  intro p hp
  exact (norm_block _ _ _ _ _ _ _).mpr (hs ((norm_mem _ _ _ _ _ _ _).mp hp))

theorem norm_dom (H D : Finset Cell) (X Y : Int) (fx fy sw : Bool) (hd : dominatesMask H D) :
    dominatesMask (normSet X Y fx fy sw H) (normSet (3*X) (3*Y) fx fy sw D) := by
  intro p hp
  obtain ⟨q,hq,hh⟩ := hd _ ((norm_block H X Y fx fy sw p).mp hp)
  refine ⟨norm (3*X) (3*Y) fx fy sw q,(norm_mem _ _ _ _ _ _ _).mpr (by simpa [denorm_norm] using hq),?_⟩
  have h := (norm_hit (3*X) (3*Y) fx fy sw (denorm (3*X) (3*Y) fx fy sw p) q).mpr hh
  simpa [norm_denorm] using h

theorem forbid_normalized (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hs : D⊆block H) (hd : dominatesMask H D) (hsmall : D.card≤2*H.card+1)
    (fx fy sw : Bool)
    (hole : denorm (w:Int) (h:Int) fx fy sw (1,1)∉H)
    (west : denorm (3*(w:Int)) (3*(h:Int)) fx fy sw (0,1)∈D) : False := by
  let H' := normSet (w:Int) (h:Int) fx fy sw H
  let D' := normSet (3*(w:Int)) (3*(h:Int)) fx fy sw D
  have hs' : D'⊆block H' := norm_sub H D _ _ fx fy sw hs
  have hd' : dominatesMask H' D' := norm_dom H D _ _ fx fy sw hd
  have hsmall' : D'.card≤2*H'.card+1 := by simpa [H',D',norm_card] using hsmall
  have hole' : ((1,1):Cell)∉H' := by
    intro hp
    exact hole ((norm_mem _ _ _ _ _ _ _).mp hp)
  have west' : ((0,1):Cell)∈D' := (norm_mem _ _ _ _ _ _ _).mpr west
  exact mask_canonical_impossible H' D' _ _ (norm_frame H w h F fx fy sw) hs' hd' hsmall' hole' west'

theorem forbid_blocked_corner (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hs : D⊆block H) (hd : dominatesMask H D) (hsmall : D.card≤2*H.card+1)
    (fx fy : Bool)
    (hole : denorm (w:Int) (h:Int) fx fy false (1,1)∉H)
    (selected : denorm (3*(w:Int)) (3*(h:Int)) fx fy false (0,1)∈D ∨
                denorm (3*(w:Int)) (3*(h:Int)) fx fy false (1,0)∈D) : False := by
  rcases selected with hw|hn
  · exact forbid_normalized H D w h F hs hd hsmall fx fy false hole hw
  · apply forbid_normalized H D w h F hs hd hsmall fx fy true
    · simpa [denorm] using hole
    · simpa [denorm] using hn

def blockedPairs (H : Finset Cell) (w h : Nat) : Prop :=
  (((1,1):Cell)∉H ∨ ((w:Int)-2,(h:Int)-2)∉H) ∧
  (((w:Int)-2,1)∉H ∨ (1,(h:Int)-2)∉H)

theorem frame_lower_exact (H D : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hb : blockedPairs H w h) (hs : D⊆block H) (hd : dominatesMask H D) :
    2*H.card+2≤D.card := by
  by_contra hn
  have small : D.card≤2*H.card+1 := by omega
  obtain ⟨hA,hE⟩ := frame_small_budget H D w h F hs hd small
  obtain ⟨⟨tx,ty⟩,ht,hta⟩:=frame_selected H D w h F hs hd hE .top
  obtain ⟨⟨bx,byy⟩,hb',hba⟩:=frame_selected H D w h F hs hd hE .bottom
  obtain ⟨⟨lx,ly⟩,hl,hla⟩:=frame_selected H D w h F hs hd hE .left
  obtain ⟨⟨rx,ry⟩,hr,hra⟩:=frame_selected H D w h F hs hd hE .right
  have htdeg := frameA_degree H w h F _ _ (hs ht) hta
  have hbdeg := frameA_degree H w h F _ _ (hs hb') hba
  have hw:=F.wide
  have hh:=F.tall
  have htb : ((tx,ty):Cell)≠(bx,byy) := by
    intro he
    have hy := congrArg Prod.snd he
    dsimp at hy
    simp [frameA,topA,unframe,edgeLen,Prod.mk.injEq] at hta hba
    omega
  have hlr : ((lx,ly):Cell)≠(rx,ry) := by
    intro he
    have hx := congrArg Prod.fst he
    dsimp at hx
    simp [frameA,topA,unframe,edgeLen,Prod.mk.injEq] at hla hra
    omega
  have which : ∀ p∈D, (maskPortNeighbors H p).card=1 → p=(tx,ty) ∨ p=(bx,byy) := by
    intro p hp hpdeg
    by_cases he : p=(tx,ty)
    · exact Or.inl he
    by_cases he' : p=(bx,byy)
    · exact Or.inr he'
    exact False.elim (mask_three_defects H D (tx,ty) (bx,byy) p ht hb' hp htb
      (Ne.symm he) (Ne.symm he') htdeg hbdeg hpdeg hA)
  have le := which _ hl (frameA_degree H w h F _ _ (hs hl) hla)
  have re := which _ hr (frameA_degree H w h F _ _ (hs hr) hra)
  rcases le with le|le
  · have re' : ((rx,ry):Cell)=(bx,byy) := by
      rcases re with e|e
      · exact False.elim (hlr (le.trans e.symm))
      · exact e
    have htl : frameA .left w h (tx,ty) := by simpa only [le] using hla
    have hbr : frameA .right w h (bx,byy) := by simpa only [re'] using hra
    have tcoord : ((tx,ty):Cell)=(0,1) ∨ (tx,ty)=(1,0) := by
      simp [frameA,topA,unframe,edgeLen,Prod.mk.injEq] at hta htl ⊢
      omega
    have bcoord : ((bx,byy):Cell)=(3*(w:Int)-1,3*(h:Int)-2) ∨ (bx,byy)=(3*(w:Int)-2,3*(h:Int)-1) := by
      simp [frameA,topA,unframe,edgeLen,Prod.mk.injEq] at hba hbr ⊢
      omega
    rcases hb.1 with ho|ho
    · apply forbid_blocked_corner H D w h F hs hd small false false
      · simpa [denorm,sub_sub] using ho
      · simp [denorm]
        rcases tcoord with he|he
        · exact Or.inl (he ▸ ht)
        · exact Or.inr (he ▸ ht)
    · apply forbid_blocked_corner H D w h F hs hd small true true
      · simpa [denorm,sub_sub] using ho
      · have hcoord : denorm (3*(w:Int)) (3*(h:Int)) true true false (0,1)=(3*(w:Int)-1,3*(h:Int)-2) ∧
            denorm (3*(w:Int)) (3*(h:Int)) true true false (1,0)=(3*(w:Int)-2,3*(h:Int)-1) := by
          simp [denorm,Prod.mk.injEq] <;> omega
        rw [hcoord.1,hcoord.2]
        rcases bcoord with he|he
        · exact Or.inl (he ▸ hb')
        · exact Or.inr (he ▸ hb')
  · have re' : ((rx,ry):Cell)=(tx,ty) := by
      rcases re with e|e
      · exact e
      · exact False.elim (hlr (le.trans e.symm))
    have htr : frameA .right w h (tx,ty) := by simpa only [re'] using hra
    have hbl : frameA .left w h (bx,byy) := by simpa only [le] using hla
    have tcoord : ((tx,ty):Cell)=(3*(w:Int)-1,1) ∨ (tx,ty)=(3*(w:Int)-2,0) := by
      simp [frameA,topA,unframe,edgeLen,Prod.mk.injEq] at hta htr ⊢
      omega
    have bcoord : ((bx,byy):Cell)=(0,3*(h:Int)-2) ∨ (bx,byy)=(1,3*(h:Int)-1) := by
      simp [frameA,topA,unframe,edgeLen,Prod.mk.injEq] at hba hbl ⊢
      omega
    rcases hb.2 with ho|ho
    · apply forbid_blocked_corner H D w h F hs hd small true false
      · simpa [denorm,sub_sub] using ho
      · have hcoord : denorm (3*(w:Int)) (3*(h:Int)) true false false (0,1)=(3*(w:Int)-1,1) ∧
            denorm (3*(w:Int)) (3*(h:Int)) true false false (1,0)=(3*(w:Int)-2,0) := by
          simp [denorm,Prod.mk.injEq] <;> omega
        rw [hcoord.1,hcoord.2]
        rcases tcoord with he|he
        · exact Or.inl (he ▸ ht)
        · exact Or.inr (he ▸ ht)
    · apply forbid_blocked_corner H D w h F hs hd small false true
      · simpa [denorm,sub_sub] using ho
      · have hcoord : denorm (3*(w:Int)) (3*(h:Int)) false true false (0,1)=(0,3*(h:Int)-2) ∧
            denorm (3*(w:Int)) (3*(h:Int)) false true false (1,0)=(1,3*(h:Int)-1) := by
          simp [denorm,Prod.mk.injEq] <;> omega
        rw [hcoord.1,hcoord.2]
        rcases bcoord with he|he
        · exact Or.inl (he ▸ hb')
        · exact Or.inr (he ▸ hb')

/-- Exact unrestricted and independent domination number on a nonrecursive family. -/
theorem frame_exact (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hb : blockedPairs H w h) (extrema : (sources H).card+(sinks H).card=2) :
    (∀ D : Finset Cell, D⊆block H → dominatesMask H D → 2*H.card+2≤D.card) ∧
    ∃ D : Finset Cell, D⊆block H ∧ dominatesMask H D ∧ independent D ∧ D.card=2*H.card+2 := by
  constructor
  · intro D hs hd
    exact frame_lower_exact H D w h F hb hs hd
  · refine ⟨coverMask H,coverMask_subset H,coverMask_dominates H,coverMask_independent H,?_⟩
    rw [coverMask_card]
    omega

/-- A simple geometric condition yielding unique monotone extrema. -/
def oddHoles (H : Finset Cell) (w h : Nat) : Prop :=
  ∀ x y : Int, 0≤x → x<(w:Int) → 0≤y → y<(h:Int) → (x,y)∉H →
    x%2=1 ∧ y%2=1

theorem odd_sources (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (holes : oddHoles H w h) : sources H={(0,0)} := by
  classical
  have hw:=F.wide
  have hh:=F.tall
  ext p
  rcases p with ⟨x,y⟩
  rw [sources_mem,Finset.mem_singleton,Prod.mk.injEq]
  constructor
  · intro hp
    have bd := F.bounded x y hp.1
    by_cases hx : x=0
    · by_cases hy : y=0
      · exact ⟨hx,hy⟩
      · have he := F.border x (y-1) (by omega) (by omega) (by omega) (by omega) (Or.inl hx)
        exact False.elim (hp.2.2 he)
    · by_cases hy : y=0
      · have he := F.border (x-1) y (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inr (Or.inl hy)))
        exact False.elim (hp.2.1 he)
      · have hl := holes (x-1) y (by omega) (by omega) (by omega) (by omega) hp.2.1
        have hd := holes x (y-1) (by omega) (by omega) (by omega) (by omega) hp.2.2
        omega
  · rintro ⟨rfl,rfl⟩
    refine ⟨F.border 0 0 (by omega) (by omega) (by omega) (by omega) (Or.inl rfl),?_,?_⟩
    · intro hp
      have he := F.bounded _ _ hp
      omega
    · intro hp
      have he := F.bounded _ _ hp
      omega

theorem odd_sinks (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (holes : oddHoles H w h) : sinks H={((w:Int)-1,(h:Int)-1)} := by
  classical
  have hw:=F.wide
  have hh:=F.tall
  ext p
  rcases p with ⟨x,y⟩
  rw [sinks_mem,Finset.mem_singleton,Prod.mk.injEq]
  constructor
  · intro hp
    have bd := F.bounded x y hp.1
    by_cases hx : x=(w:Int)-1
    · by_cases hy : y=(h:Int)-1
      · exact ⟨hx,hy⟩
      · have he := F.border x (y+1) (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl hx))
        exact False.elim (hp.2.2 he)
    · by_cases hy : y=(h:Int)-1
      · have he := F.border (x+1) y (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inr (Or.inr hy)))
        exact False.elim (hp.2.1 he)
      · have hl := holes (x+1) y (by omega) (by omega) (by omega) (by omega) hp.2.1
        have hd := holes x (y+1) (by omega) (by omega) (by omega) (by omega) hp.2.2
        omega
  · rintro ⟨rfl,rfl⟩
    refine ⟨F.border _ _ (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl rfl)),?_,?_⟩
    · intro hp
      have he := F.bounded _ _ hp
      omega
    · intro hp
      have he := F.bounded _ _ hp
      omega

/-- Explicit nonrecursive family: arbitrary holes in the odd-odd sublattice,
    with the required two corner pairs blocked. -/
theorem odd_hole_exact (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hb : blockedPairs H w h) (holes : oddHoles H w h) :
    (∀ D : Finset Cell, D⊆block H → dominatesMask H D → 2*H.card+2≤D.card) ∧
    ∃ D : Finset Cell, D⊆block H ∧ dominatesMask H D ∧ independent D ∧ D.card=2*H.card+2 := by
  apply frame_exact H w h F hb
  rw [odd_sources H w h F holes,odd_sinks H w h F holes]
  simp

/-- Reflection allows the other diagonal orientation as well. -/
theorem norm_independent (D : Finset Cell) (X Y : Int) (fx fy sw : Bool) (hd : independent D) :
    independent (normSet X Y fx fy sw D) := by
  intro p hp q hq ha
  have hp' := (norm_mem _ _ _ _ _ _ _).mp hp
  have hq' := (norm_mem _ _ _ _ _ _ _).mp hq
  apply hd _ hp' _ hq'
  have hh : hit (denorm X Y fx fy sw p) (denorm X Y fx fy sw q) := by
    apply (norm_hit X Y fx fy sw _ _).mp
    simpa [norm_denorm,hit] using (Or.inr ha : p=q ∨ adjacent p q)
  rcases hh with he|he
  · have eq := congrArg (norm X Y fx fy sw) he
    have eq' : p=q := by simpa [norm_denorm] using eq
    subst q
    rcases p with ⟨x,y⟩
    simp [adjacent] at ha
  · exact he

theorem flip_twice (X Y : Int) (H : Finset Cell) :
    normSet X Y false true false (normSet X Y false true false H)=H := by
  ext p
  rw [norm_mem,norm_mem]
  rcases p with ⟨x,y⟩
  simp [denorm]

theorem frame_exact_either (H : Finset Cell) (w h : Nat) (F : Frame H w h)
    (hb : blockedPairs H w h)
    (extrema : (sources H).card+(sinks H).card=2 ∨
      (sources (normSet (w:Int) (h:Int) false true false H)).card+
      (sinks (normSet (w:Int) (h:Int) false true false H)).card=2) :
    (∀ D : Finset Cell, D⊆block H → dominatesMask H D → 2*H.card+2≤D.card) ∧
    ∃ D : Finset Cell, D⊆block H ∧ dominatesMask H D ∧ independent D ∧ D.card=2*H.card+2 := by
  rcases extrema with he|he
  · exact frame_exact H w h F hb he
  constructor
  · intro D hs hd
    exact frame_lower_exact H D w h F hb hs hd
  let H' := normSet (w:Int) (h:Int) false true false H
  obtain ⟨D,hs,hd,hi,hc⟩ := arbitrary_upper H'
  have hcard : H'.card=H.card := norm_card _ _ _ _ _ _
  have hdcard : D.card=2*H.card+2 := by
    change (sources H').card+(sinks H').card=2 at he
    omega
  let D' := normSet (3*(w:Int)) (3*(h:Int)) false true false D
  refine ⟨D',?_,?_,norm_independent D _ _ _ _ _ hi,?_⟩
  · have hh := norm_sub H' D (w:Int) (h:Int) false true false hs
    simpa [H',D',flip_twice] using hh
  · have hh := norm_dom H' D (w:Int) (h:Int) false true false hd
    simpa [H',D',flip_twice] using hh
  · simpa [D',norm_card] using hdcard

#print axioms odd_hole_exact
#print axioms frame_exact_either

#print axioms norm_frame
#print axioms frame_lower_exact
#print axioms frame_exact

#print axioms mask_canonical_impossible

#print axioms frame_budget
#print axioms frame_lower
#print axioms frame_small_budget

#print axioms frame_witness

#print axioms mask_budget
#print axioms arbitrary_lower

#print axioms block_card
#print axioms arbitrary_upper

end RecursivePerforated.General
