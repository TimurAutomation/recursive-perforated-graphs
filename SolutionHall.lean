module

public import HallSpec
public import HallSets
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace RecursivePerforated.FixedCorner.Specification
open RecursivePerforated.Geometry RecursivePerforated.General RecursivePerforated.FixedCorner

theorem flip_selection (H : Finset Cell) (x : Port H → Prop) :
    portSelection H (flip (left H) (flip (left H) x))=portSelection H x := by
  congr 1
  funext p
  exact propext (flip_involutive _ _ _)

theorem union_label (H C : Finset Cell) (i : Bool) (x : Port H → Prop)
    (hc : validLabel H C i) (v : Cell) :
    v∈C ↔ v∈C ∪ portSelection H x ∧ cornerResid v := by
  constructor
  · intro h; exact ⟨Finset.mem_union.mpr (Or.inl h),(hc.1 _ h).2⟩
  · rintro ⟨h,hc'⟩
    rcases Finset.mem_union.mp h with h|h
    · exact h
    · obtain ⟨p,rfl,_⟩ := (mem_portSelection H x v).mp h
      exact False.elim ((block_partition H p.val (maskPorts_subset H p.property)).2.2 ⟨port_res H p,hc'⟩)

theorem conditional_budget (H C : Finset Cell) (i : Bool) (k : Int) :
    hasLabel H C i k ↔ labelHall H C i k := by
  classical
  constructor
  · rintro ⟨D,hd,hC,hk⟩
    have hcEq : C=cornerPart D := by ext v; rw [hC,cornerPart_mem]
    have hc : validLabel H C i := by rw [hcEq]; exact split_label H D i hd.1 hd.2.2
    let x : Port H → Prop := fun p => p.val∈D
    let y := flip (left H) x
    have he : C ∪ portSelection H (flip (left H) y)=D := by
      rw [show portSelection H (flip (left H) y)=portSelection H x from flip_selection H x,hcEq]
      exact split_original H D hd.1
    have hraw : rawOK (needs H C) (touches H) (bans H C i) (exclusions H i) (flip (left H) y) := by
      apply (union_original H C i _ hc).mpr
      rw [he]; exact hd.2
    have hf : feasible (A H C i) (U1 H C i) (U0 H C i) y :=
      (original_clause_feasible H C i y).mp hraw
    have hcon := (feasible_iff_consistent (A H C i) (U1 H C i) (U0 H C i)).mp ⟨y,hf⟩
    have hcard := label_union_card H C i (flip (left H) y) hc
    rw [he,flip_card] at hcard
    have hb : ((allSelected (left H) y).card:Int)≤k-C.card := by omega
    obtain ⟨X,hX,hdef⟩ := (fixed_label_hall (A H C i) (U1 H C i) (U0 H C i) (left H) hcon (k-C.card)).mp ⟨y,hf,hb⟩
    exact ⟨hc,hcon,X,hX,by omega⟩
  · rintro ⟨hc,hcon,X,hX,hdef⟩
    have hb : ((fixedSelected (A H C i) (U1 H C i) (U0 H C i) (left H)).card:Int)+
      (freeRight (A H C i) (U1 H C i) (U0 H C i) (left H)).card-(k-C.card) ≤
      (X.card:Int)-(hallNeighbors (A H C i) (U1 H C i) (U0 H C i) (left H) X).card := by omega
    obtain ⟨y,hf,hy⟩ := (fixed_label_hall (A H C i) (U1 H C i) (U0 H C i) (left H) hcon (k-C.card)).mpr ⟨X,hX,hb⟩
    let x := flip (left H) y
    have hraw := (original_clause_feasible H C i y).mpr hf
    have hd := (union_original H C i x hc).mp hraw
    have hcard := label_union_card H C i x hc
    rw [show (portSelection H x).card=(allSelected (left H) y).card from flip_card H y] at hcard
    exact ⟨C ∪ portSelection H x,⟨union_subset_block H C i x hc,hd⟩,union_label H C i x hc,by omega⟩

theorem global_budget (H : Finset Cell) (i : Bool) (k : Int) :
    origBudget H i k ↔ hallBudget H i k := by
  constructor
  · rintro ⟨D,hd,hk⟩
    exact ⟨cornerPart D,(conditional_budget H _ i k).mp ⟨D,hd,cornerPart_mem D,hk⟩⟩
  · rintro ⟨C,hC⟩
    obtain ⟨D,hd,_,hk⟩ := (conditional_budget H C i k).mpr hC
    exact ⟨D,hd,hk⟩

theorem minimum_equiv (H : Finset Cell) (i : Bool) (k : Int) :
    minimum (origBudget H i) k ↔ globalOpt H i k := by
  unfold minimum globalOpt
  simp only [global_budget,minimum]

theorem label_mono (H C : Finset Cell) (k : Int) : labelHall H C true k → labelHall H C false k := by
  intro h
  obtain ⟨D,hd,hC,hk⟩ := (conditional_budget H C true k).mpr h
  exact (conditional_budget H C false k).mp ⟨D,⟨hd.1,hd.2.1,by simp⟩,hC,hk⟩

theorem least_label (H C : Finset Cell) (i : Bool) (k : Int)
    (hk : labelHall H C i k) : ∃ a : Int, labelOpt H C i a := by
  classical
  obtain ⟨D,hd,hC,hcard⟩ := (conditional_budget H C i k).mpr hk
  let P (n : Nat) := labelHall H C i (n:Int)
  have he : ∃ n, P n := ⟨D.card,(conditional_budget H C i _).mp ⟨D,hd,hC,le_rfl⟩⟩
  refine ⟨(Nat.find he:Int),Nat.find_spec he,?_⟩
  intro b hb
  obtain ⟨E,heD,heC,hbE⟩ := (conditional_budget H C i b).mpr hb
  have hn : P E.card := (conditional_budget H C i _).mp ⟨E,heD,heC,le_rfl⟩
  have h := Nat.find_min' he hn
  omega

theorem global_exists (H : Finset Cell) (i : Bool) : ∃ k : Int, globalOpt H i k := by
  classical
  obtain ⟨D,hs,hd,hi,_⟩ := arbitrary_upper H
  let P (n : Nat) := hallBudget H i (n:Int)
  have he : ∃ n, P n := ⟨D.card,(global_budget H i _).mp ⟨D,⟨hs,hd,fun _ => hi⟩,le_rfl⟩⟩
  refine ⟨(Nat.find he:Int),Nat.find_spec he,?_⟩
  intro b hb
  obtain ⟨E,heD,hbE⟩ := (global_budget H i b).mpr hb
  have hn : P E.card := (global_budget H i _).mp ⟨E,heD,le_rfl⟩
  have h := Nat.find_min' he hn
  omega

theorem gap_exact (H : Finset Cell) (g j : Int)
    (hg : globalOpt H false g) (hi : globalOpt H true j) :
    g≤j ∧
    (∀ C a b, labelOpt H C false a → labelOpt H C true b →
      g≤a ∧ a≤b ∧ j-g≤(a-g)+(b-a)) ∧
    (∃ C a b, labelOpt H C false a ∧ labelOpt H C true b ∧ j-g=(a-g)+(b-a)) ∧
    (g=j ↔ ∃ C, labelOpt H C false g ∧ labelOpt H C true g) := by
  obtain ⟨C,hC⟩ := hi.1
  have hCordinary := label_mono H C j hC
  have hgj := hg.2 j ⟨C,hCordinary⟩
  obtain ⟨a,ha⟩ := least_label H C false j hCordinary
  have hb : labelOpt H C true j := ⟨hC,fun k hk => hi.2 k ⟨C,hk⟩⟩
  refine ⟨hgj,?_,⟨C,a,j,ha,hb,by omega⟩,?_⟩
  · intro D x y hx hy
    have h1 := hg.2 x ⟨D,hx.1⟩
    have h2 := hx.2 y (label_mono H D y hy.1)
    have h3 := hi.2 y ⟨D,hy.1⟩
    exact ⟨h1,h2,by omega⟩
  · constructor
    · intro he
      subst j
      exact ⟨C,⟨hCordinary,fun k hk => hg.2 k ⟨C,hk⟩⟩,hb⟩
    · rintro ⟨D,_,hD⟩
      have h := hi.2 g ⟨D,hD.1⟩
      omega

end RecursivePerforated.FixedCorner.Specification
#print axioms RecursivePerforated.FixedCorner.Specification.conditional_budget
#print axioms RecursivePerforated.FixedCorner.Specification.global_budget
#print axioms RecursivePerforated.FixedCorner.Specification.global_exists
#print axioms RecursivePerforated.FixedCorner.Specification.gap_exact
