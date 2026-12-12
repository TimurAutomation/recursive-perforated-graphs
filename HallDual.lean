module

public import HallDualSpec
public import SolutionHall

@[expose] public section

namespace RecursivePerforated.FixedCorner.Specification
open RecursivePerforated.Geometry RecursivePerforated.General RecursivePerforated.FixedCorner

noncomputable def liftSet {V : Type*} [DecidableEq V] (S X : Finset V) : Finset {v : V // v∈S} := by
  classical
  exact Finset.univ.filter (fun v => v.val∈X)

theorem lift_image {V : Type*} [DecidableEq V] (S X : Finset V) (hX : X⊆S) :
    (liftSet S X).image Subtype.val=X := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    unfold liftSet at hp
    exact (Finset.mem_filter.mp hp).2
  · intro hv
    let p : {v : V // v∈S} := ⟨v,hX hv⟩
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩

theorem image_card {V : Type*} [DecidableEq V] (S : Finset V) (X : Finset {v : V // v∈S}) :
    (X.image Subtype.val).card=X.card :=
  Finset.card_image_of_injective _ Subtype.val_injective

theorem neighbor_image (H C : Finset Cell) (i : Bool) (Y : Finset (Right H C i)) :
    (neighbors (J H C i) Y).image Subtype.val =
      hallNeighbors (A H C i) (U1 H C i) (U0 H C i) (left H) (Y.image Subtype.val) := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨r,hr,hJ⟩ := (mem_neighbors (J H C i) Y l).mp hl
    unfold hallNeighbors
    exact Finset.mem_filter.mpr ⟨l.property,r.val,Finset.mem_image.mpr ⟨r,hr,rfl⟩,hJ⟩
  · intro hp
    unfold hallNeighbors at hp
    obtain ⟨hl,r,hr,hreach⟩ := Finset.mem_filter.mp hp
    obtain ⟨r',hr',rfl⟩ := Finset.mem_image.mp hr
    let l : Left H C i := ⟨p,hl⟩
    exact Finset.mem_image.mpr ⟨l,(mem_neighbors (J H C i) Y l).mpr ⟨r',hr',hreach⟩,rfl⟩

theorem hall_transfer (H C : Finset Cell) (i : Bool) (k : Int) :
    (∃ X ⊆ Rset H C i, ((Rset H C i).card:Int)-k ≤
      (X.card:Int)-(hallNeighbors (A H C i) (U1 H C i) (U0 H C i) (left H) X).card) ↔
    ∃ Y : Finset (Right H C i), (Fintype.card (Right H C i):Int)-k≤
      (Y.card:Int)-(neighbors (J H C i) Y).card := by
  classical
  have hR : Fintype.card (Right H C i)=(Rset H C i).card := Fintype.card_coe _
  constructor
  · rintro ⟨X,hX,hdef⟩
    let Y := liftSet (Rset H C i) X
    have hY : Y.image Subtype.val=X := lift_image _ _ hX
    have hc := image_card (Rset H C i) Y
    rw [hY] at hc
    have hn := image_card (Lset H C i) (neighbors (J H C i) Y)
    rw [neighbor_image H C i Y,hY] at hn
    exact ⟨Y,by rw [hR,←hc,←hn]; exact hdef⟩
  · rintro ⟨Y,hY⟩
    let X := Y.image Subtype.val
    have hX : X⊆Rset H C i := by
      intro p hp
      obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hp
      exact r.property
    have hc : X.card=Y.card := image_card _ Y
    have hn := image_card (Lset H C i) (neighbors (J H C i) Y)
    rw [neighbor_image H C i Y] at hn
    refine ⟨X,hX,?_⟩
    rw [hc,show (hallNeighbors (A H C i) (U1 H C i) (U0 H C i) (left H) X).card=(neighbors (J H C i) Y).card from hn,←hR]
    exact hY

theorem matching_formula (H C : Finset Cell) (i : Bool) (k : Int) :
    labelHall H C i k ↔ ∃ n, matchingCost H C i n ∧ n≤k := by
  classical
  obtain ⟨m,hm⟩ := matching_exists (J H C i)
  constructor
  · rintro ⟨hc,hcon,X,hX,hdef⟩
    have he : ((Rset H C i).card:Int)-(k-C.card-forcedCount H C i) ≤
      (X.card:Int)-(hallNeighbors (A H C i) (U1 H C i) (U0 H C i) (left H) X).card := by
      unfold Rset forcedCount
      omega
    have hb := (hall_transfer H C i (k-C.card-forcedCount H C i)).mp ⟨X,hX,he⟩
    have h := (matching_hall (J H C i) m hm _).mpr hb
    exact ⟨(C.card:Int)+forcedCount H C i+m,⟨hc,hcon,m,hm,rfl⟩,by omega⟩
  · rintro ⟨n,⟨hc,hcon,m',hm',he⟩,hn⟩
    have h : (m':Int)≤k-C.card-forcedCount H C i := by omega
    obtain ⟨X,hX,hdef⟩ := (hall_transfer H C i _).mpr ((matching_hall (J H C i) m' hm' _).mp h)
    unfold Rset forcedCount at hdef
    exact ⟨hc,hcon,X,hX,by omega⟩

theorem matching_cost_unique (H C : Finset Cell) (i : Bool) (a b : Int)
    (ha : matchingCost H C i a) (hb : matchingCost H C i b) : a=b := by
  obtain ⟨_,_,m,hm,he⟩ := ha
  obtain ⟨_,_,n,hn,hf⟩ := hb
  obtain ⟨S,f,hs,hS⟩ := hm.1
  obtain ⟨T,g,ht,hT⟩ := hn.1
  have h1 := hm.2 T g ht
  have h2 := hn.2 S f hs
  omega

theorem exact_conditional_matching (H C : Finset Cell) (i : Bool) (k : Int) :
    minimum (hasLabel H C i) k ↔ matchingCost H C i k := by
  constructor
  · intro h
    obtain ⟨n,hn,hk⟩ := (matching_formula H C i k).mp ((conditional_budget H C i k).mp h.1)
    have h' := (conditional_budget H C i n).mpr ((matching_formula H C i n).mpr ⟨n,hn,le_rfl⟩)
    have hle := h.2 n h'
    have he : n=k := by omega
    exact he ▸ hn
  · intro h
    refine ⟨(conditional_budget H C i k).mpr ((matching_formula H C i k).mpr ⟨k,h,le_rfl⟩),?_⟩
    intro n hn
    obtain ⟨m,hm,hle⟩ := (matching_formula H C i n).mp ((conditional_budget H C i n).mp hn)
    rwa [matching_cost_unique H C i m k hm h] at hle

end RecursivePerforated.FixedCorner.Specification
#print axioms RecursivePerforated.FixedCorner.Specification.exact_conditional_matching
