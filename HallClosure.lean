module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace RecursivePerforated.FixedCorner
variable {V : Type*}

/-- Reachability includes the length-zero path and extends by one arc. -/
inductive Reach (arc : V → V → Prop) : V → V → Prop
  | refl (v : V) : Reach arc v v
  | step {u v w : V} : Reach arc u v → arc v w → Reach arc u w

theorem reach_trans {arc : V → V → Prop} {u v w : V}
    (h : Reach arc u v) (k : Reach arc v w) : Reach arc u w := by
  induction k with
  | refl => exact h
  | step _ ha ih => exact Reach.step ih ha

def forcedOne (arc : V → V → Prop) (U1 : V → Prop) (v : V) : Prop :=
  ∃ u, U1 u ∧ Reach arc u v

def forcedZero (arc : V → V → Prop) (U0 : V → Prop) (v : V) : Prop :=
  ∃ u, U0 u ∧ Reach arc v u

def free (arc : V → V → Prop) (U1 U0 : V → Prop) (v : V) : Prop :=
  ¬ forcedOne arc U1 v ∧ ¬ forcedZero arc U0 v

def feasible (arc : V → V → Prop) (U1 U0 y : V → Prop) : Prop :=
  (∀ v, U1 v → y v) ∧ (∀ v, U0 v → ¬ y v) ∧
  (∀ u v, arc u v → y u → y v)

def consistent (arc : V → V → Prop) (U1 U0 : V → Prop) : Prop :=
  ∀ v, forcedOne arc U1 v → ¬ forcedZero arc U0 v

theorem feasible_reach {arc : V → V → Prop} {U1 U0 y : V → Prop}
    (hy : feasible arc U1 U0 y) {u v : V} (h : Reach arc u v) (hu : y u) : y v := by
  induction h with
  | refl => exact hu
  | step _ ha ih => exact hy.2.2 _ _ ha ih

theorem feasible_forced_one {arc : V → V → Prop} {U1 U0 y : V → Prop}
    (hy : feasible arc U1 U0 y) {v : V} (h : forcedOne arc U1 v) : y v := by
  obtain ⟨u,hu,hr⟩ := h
  exact feasible_reach hy hr (hy.1 u hu)

theorem feasible_forced_zero {arc : V → V → Prop} {U1 U0 y : V → Prop}
    (hy : feasible arc U1 U0 y) {v : V} (h : forcedZero arc U0 v) : ¬ y v := by
  obtain ⟨u,hu,hr⟩ := h
  intro hv
  exact hy.2.1 u hu (feasible_reach hy hr hv)

/-- A forced-one-to-forced-zero path is exactly the obstruction, not just
a necessary local condition. -/
theorem feasible_iff_consistent (arc : V → V → Prop) (U1 U0 : V → Prop) :
    (∃ y : V → Prop, feasible arc U1 U0 y) ↔ consistent arc U1 U0 := by
  constructor
  · rintro ⟨y,hy⟩ v h1 h0
    exact feasible_forced_zero hy h0 (feasible_forced_one hy h1)
  · intro hc
    refine ⟨forcedOne arc U1,?_,?_,?_⟩
    · intro v hv; exact ⟨v,hv,Reach.refl v⟩
    · intro v hv h1; exact hc v h1 ⟨v,hv,Reach.refl v⟩
    · rintro u v huv ⟨r,hr,hru⟩
      exact ⟨r,hr,Reach.step hru huv⟩

/-- Selection uses the parity transform x=y on L and x=not y on R. -/
def chosen (L R y : V → Prop) (v : V) : Prop :=
  (L v ∧ y v) ∨ (R v ∧ ¬ y v)

def cover (arc : V → V → Prop) (U1 U0 L R Z : V → Prop) : Prop :=
  ∀ r l, R r → L l → free arc U1 U0 r → free arc U1 U0 l →
    Reach arc r l → Z r ∨ Z l

theorem selected_cover (arc : V → V → Prop) (U1 U0 L R y : V → Prop)
    (hy : feasible arc U1 U0 y) :
    cover arc U1 U0 L R (fun v => free arc U1 U0 v ∧ chosen L R y v) := by
  classical
  intro r l hr hl hrf hlf hreach
  by_cases hry : y r
  · exact Or.inr ⟨hlf,Or.inl ⟨hl,feasible_reach hy hreach hry⟩⟩
  · exact Or.inl ⟨hrf,Or.inr ⟨hr,hry⟩⟩

def coverAssignment (arc : V → V → Prop) (U1 U0 R Z : V → Prop) (v : V) : Prop :=
  forcedOne arc U1 v ∨
    ∃ r, R r ∧ free arc U1 U0 r ∧ ¬ Z r ∧ Reach arc r v

theorem cover_assignment_feasible (arc : V → V → Prop) (U1 U0 R Z : V → Prop)
    (hc : consistent arc U1 U0) :
    feasible arc U1 U0 (coverAssignment arc U1 U0 R Z) := by
  refine ⟨?_,?_,?_⟩
  · intro v hv; exact Or.inl ⟨v,hv,Reach.refl v⟩
  · intro v hv hy
    rcases hy with h1|⟨r,hr,hfree,hz,hreach⟩
    · exact hc v h1 ⟨v,hv,Reach.refl v⟩
    · exact hfree.2 ⟨v,hv,hreach⟩
  · intro u v ha hy
    rcases hy with ⟨r,hr,hreach⟩|⟨r,hr,hfree,hz,hreach⟩
    · exact Or.inl ⟨r,hr,Reach.step hreach ha⟩
    · exact Or.inr ⟨r,hr,hfree,hz,Reach.step hreach ha⟩

theorem cover_assignment_subset (arc : V → V → Prop) (U1 U0 L R Z : V → Prop)
    (hZ : cover arc U1 U0 L R Z) :
    ∀ v, free arc U1 U0 v → chosen L R (coverAssignment arc U1 U0 R Z) v → Z v := by
  classical
  intro v hv h
  rcases h with ⟨hl,hy⟩|⟨hr,hy⟩
  · rcases hy with hf|⟨r,hr,hfree,hz,hreach⟩
    · exact False.elim (hv.1 hf)
    · exact (hZ r v hr hl hfree hv hreach).resolve_left hz
  · by_contra hn
    exact hy (Or.inr ⟨v,hr,hv,hn,Reach.refl v⟩)

/-- Exact two-way reduction of the free-variable optimization to vertex
cover: every feasible assignment yields a cover, every cover constructs
a feasible assignment whose free selections are contained in it.
No claim of a polynomial outer junction-label optimization. -/
theorem reachability_cover_reduction (arc : V → V → Prop) (U1 U0 L R : V → Prop)
    (hc : consistent arc U1 U0) :
    (∀ y, feasible arc U1 U0 y →
      cover arc U1 U0 L R (fun v => free arc U1 U0 v ∧ chosen L R y v)) ∧
    (∀ Z, cover arc U1 U0 L R Z →
      ∃ y, feasible arc U1 U0 y ∧
        ∀ v, free arc U1 U0 v → chosen L R y v → Z v) := by
  refine ⟨fun y hy => selected_cover arc U1 U0 L R y hy,?_⟩
  intro Z hZ
  exact ⟨coverAssignment arc U1 U0 R Z,cover_assignment_feasible arc U1 U0 R Z hc,
    cover_assignment_subset arc U1 U0 L R Z hZ⟩

end RecursivePerforated.FixedCorner
#print axioms RecursivePerforated.FixedCorner.feasible_iff_consistent
#print axioms RecursivePerforated.FixedCorner.reachability_cover_reduction
