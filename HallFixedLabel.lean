module

public import HallClosure
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace RecursivePerforated.FixedCorner
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def fixedSelected (arc : V → V → Prop) (U1 U0 L : V → Prop) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => (forcedOne arc U1 v ∧ L v) ∨ (forcedZero arc U0 v ∧ ¬L v))

noncomputable def freeLeft (arc : V → V → Prop) (U1 U0 L : V → Prop) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => free arc U1 U0 v ∧ L v)

noncomputable def freeRight (arc : V → V → Prop) (U1 U0 L : V → Prop) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => free arc U1 U0 v ∧ ¬L v)

noncomputable def freeSelected (arc : V → V → Prop) (U1 U0 L y : V → Prop) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => free arc U1 U0 v ∧ chosen L (fun v => ¬L v) y v)

noncomputable def allSelected (L y : V → Prop) : Finset V := by
  classical
  exact Finset.univ.filter (chosen L (fun v => ¬L v) y)

noncomputable def hallNeighbors (arc : V → V → Prop) (U1 U0 L : V → Prop) (X : Finset V) : Finset V := by
  classical
  exact (freeLeft arc U1 U0 L).filter (fun l => ∃ r ∈ X, Reach arc r l)

theorem selected_partition (arc : V → V → Prop) (U1 U0 L y : V → Prop)
    (hy : feasible arc U1 U0 y) :
    allSelected L y = fixedSelected arc U1 U0 L ∪ freeSelected arc U1 U0 L y := by
  classical
  ext v
  have h1 : forcedOne arc U1 v → y v := feasible_forced_one hy
  have h0 : forcedZero arc U0 v → ¬y v := feasible_forced_zero hy
  have ha : v ∈ allSelected L y ↔ chosen L (fun v => ¬L v) y v := by
    unfold allSelected
    exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have hb : v ∈ fixedSelected arc U1 U0 L ↔ (forcedOne arc U1 v ∧ L v) ∨ (forcedZero arc U0 v ∧ ¬L v) := by
    unfold fixedSelected
    exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have hc : v ∈ freeSelected arc U1 U0 L y ↔ free arc U1 U0 v ∧ chosen L (fun v => ¬L v) y v := by
    unfold freeSelected
    exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  rw [ha,Finset.mem_union,hb,hc]
  simp only [free,chosen]
  tauto

theorem fixed_free_disjoint (arc : V → V → Prop) (U1 U0 L y : V → Prop) :
    Disjoint (fixedSelected arc U1 U0 L) (freeSelected arc U1 U0 L y) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hv hq
  simp only [fixedSelected,Finset.mem_filter,Finset.mem_univ,true_and] at hv
  unfold freeSelected at hq
  have hfree := (Finset.mem_filter.mp hq).2.1
  unfold free at hfree
  rcases hv with h | h
  · exact hfree.1 h.1
  · exact hfree.2 h.1

theorem selected_card (arc : V → V → Prop) (U1 U0 L y : V → Prop)
    (hy : feasible arc U1 U0 y) :
    (allSelected L y).card=(fixedSelected arc U1 U0 L).card+(freeSelected arc U1 U0 L y).card := by
  rw [selected_partition arc U1 U0 L y hy,Finset.card_union_of_disjoint (fixed_free_disjoint arc U1 U0 L y)]

theorem hall_subset_from_assignment (arc : V → V → Prop) (U1 U0 L y : V → Prop)
    (hy : feasible arc U1 U0 y) :
    ∃ X ⊆ freeRight arc U1 U0 L,
      (fixedSelected arc U1 U0 L).card+((freeRight arc U1 U0 L) \ X).card+
        (hallNeighbors arc U1 U0 L X).card ≤ (allSelected L y).card := by
  classical
  let R := freeRight arc U1 U0 L
  let X := R.filter y
  let N := hallNeighbors arc U1 U0 L X
  have hX : X⊆R := Finset.filter_subset _ _
  have hR : R \ X ⊆ freeSelected arc U1 U0 L y := by
    intro v hv
    have hh := Finset.mem_sdiff.mp hv
    have hr : free arc U1 U0 v ∧ ¬L v := by simpa [R,freeRight] using hh.1
    have hyn : ¬ y v := fun h => hh.2 (Finset.mem_filter.mpr ⟨hh.1,h⟩)
    unfold freeSelected
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr.1,Or.inr ⟨hr.2,hyn⟩⟩
  have hN : N⊆freeSelected arc U1 U0 L y := by
    intro l hl
    have hh : (free arc U1 U0 l ∧ L l) ∧ ∃ r ∈ X, Reach arc r l := by
      simpa [N,hallNeighbors,freeLeft] using hl
    obtain ⟨r,hr,hreach⟩ := hh.2
    have hyr := (Finset.mem_filter.mp hr).2
    have hyl := feasible_reach hy hreach hyr
    unfold freeSelected
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.1.1,Or.inl ⟨hh.1.2,hyl⟩⟩
  have hdis : Disjoint (R \ X) N := by
    apply Finset.disjoint_left.mpr
    intro v hv hN
    have hr : ¬L v := by
      have hh := (Finset.mem_sdiff.mp hv).1
      simp [R,freeRight] at hh
      exact hh.2
    have hl : L v := by simp [N,hallNeighbors,freeLeft] at hN; exact hN.1.2
    exact hr hl
  have hu : (R \ X) ∪ N ⊆ freeSelected arc U1 U0 L y := Finset.union_subset hR hN
  have hc := Finset.card_le_card hu
  rw [Finset.card_union_of_disjoint hdis] at hc
  rw [selected_card _ _ _ _ _ hy]
  change ((freeRight arc U1 U0 L) \ X).card+(hallNeighbors arc U1 U0 L X).card ≤ (freeSelected arc U1 U0 L y).card at hc
  exact ⟨X,hX,by omega⟩

theorem assignment_from_hall_subset (arc : V → V → Prop) (U1 U0 L : V → Prop)
    (hc : consistent arc U1 U0) (X : Finset V) (hX : X⊆freeRight arc U1 U0 L) :
    ∃ y : V → Prop, feasible arc U1 U0 y ∧
      (allSelected L y).card ≤ (fixedSelected arc U1 U0 L).card+
        ((freeRight arc U1 U0 L) \ X).card+(hallNeighbors arc U1 U0 L X).card := by
  classical
  let R := freeRight arc U1 U0 L
  let N := hallNeighbors arc U1 U0 L X
  let Z := (R \ X) ∪ N
  have hZ : cover arc U1 U0 L (fun v => ¬ L v) (fun v => v∈Z) := by
    intro r l hr hl hrf hlf hreach
    have hr' : r∈R := by simp [R,freeRight,hr,hrf]
    by_cases h : r∈X
    · right
      apply Finset.mem_union.mpr
      right
      simp [N,hallNeighbors,freeLeft,hl,hlf]
      exact ⟨r,h,hreach⟩
    · exact Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hr',h⟩)))
  obtain ⟨y,hy,hsub⟩ := (reachability_cover_reduction arc U1 U0 L (fun v => ¬L v) hc).2 _ hZ
  have hs : freeSelected arc U1 U0 L y⊆Z := by
    intro v hv
    simp [freeSelected] at hv
    exact hsub v hv.1 hv.2
  have hcard := Finset.card_le_card hs
  have hu := Finset.card_union_le (R \ X) N
  refine ⟨y,hy,?_⟩
  rw [selected_card _ _ _ _ _ hy]
  change (freeSelected arc U1 U0 L y).card ≤ (R \ X ∪ N).card at hcard
  change (fixedSelected arc U1 U0 L).card+(freeSelected arc U1 U0 L y).card ≤ (fixedSelected arc U1 U0 L).card+(R \ X).card+N.card
  omega

/-- Exact Hall budget for the entire fixed-label implication problem.
This quantifies over original feasible assignments, not just covers. -/
theorem fixed_label_hall (arc : V → V → Prop) (U1 U0 L : V → Prop)
    (hc : consistent arc U1 U0) (k : Int) :
    (∃ y : V → Prop, feasible arc U1 U0 y ∧ ((allSelected L y).card:Int)≤k) ↔
    ∃ X ⊆ freeRight arc U1 U0 L,
      ((fixedSelected arc U1 U0 L).card:Int)+(freeRight arc U1 U0 L).card-k
        ≤ (X.card:Int)-(hallNeighbors arc U1 U0 L X).card := by
  constructor
  · rintro ⟨y,hy,hk⟩
    obtain ⟨X,hX,hh⟩ := hall_subset_from_assignment arc U1 U0 L y hy
    have he := Finset.card_sdiff_of_subset hX
    have hle := Finset.card_le_card hX
    exact ⟨X,hX,by omega⟩
  · rintro ⟨X,hX,hk⟩
    obtain ⟨y,hy,hh⟩ := assignment_from_hall_subset arc U1 U0 L hc X hX
    have he := Finset.card_sdiff_of_subset hX
    have hle := Finset.card_le_card hX
    exact ⟨y,hy,by omega⟩

end RecursivePerforated.FixedCorner
#print axioms RecursivePerforated.FixedCorner.fixed_label_hall
