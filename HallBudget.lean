module

public import HallClosure
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card

@[expose] public section


namespace RecursivePerforated.FixedCorner
variable {R L : Type*} [Fintype R] [Fintype L] [DecidableEq R] [DecidableEq L]

def neighbors (J : R → L → Prop) [DecidableRel J] (X : Finset R) : Finset L :=
  X.biUnion (fun r => Finset.univ.filter (J r))

theorem mem_neighbors (J : R → L → Prop) [DecidableRel J] (X : Finset R) (l : L) :
    l ∈ neighbors J X ↔ ∃ r ∈ X, J r l := by
  simp [neighbors]

def bipartiteCover (J : R → L → Prop) (A : Finset R) (B : Finset L) : Prop :=
  ∀ r l, J r l → r ∈ A ∨ l ∈ B

/-- Every cover yields a Hall subset with no greater cost. -/
theorem cover_to_hall (J : R → L → Prop) [DecidableRel J]
    (A : Finset R) (B : Finset L) (h : bipartiteCover J A B) :
    ∃ X : Finset R, (Finset.univ \ X).card+(neighbors J X).card ≤ A.card+B.card := by
  let X := Finset.univ \ A
  have hn : neighbors J X ⊆ B := by
    intro l hl
    obtain ⟨r,hr,hJ⟩ := (mem_neighbors J X l).mp hl
    have hr' : r ∉ A := (Finset.mem_sdiff.mp hr).2
    exact (h r l hJ).resolve_left hr'
  have he : Finset.univ \ X = A := by
    ext r
    simp [X]
  exact ⟨X,by rw [he]; exact Nat.add_le_add_left (Finset.card_le_card hn) _⟩

/-- Conversely the canonical cover of a Hall subset is its right
complement together with its left neighborhood. -/
theorem hall_to_cover (J : R → L → Prop) [DecidableRel J] (X : Finset R) :
    bipartiteCover J (Finset.univ \ X) (neighbors J X) := by
  intro r l hJ
  by_cases hx : r ∈ X
  · exact Or.inr ((mem_neighbors J X l).mpr ⟨r,hx,hJ⟩)
  · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hx⟩)

/-- Exact Hall budget theorem, avoiding any external optimization
oracle: negative budgets are addressed by the corresponding Int law. -/
theorem hall_budget_iff (J : R → L → Prop) [DecidableRel J] (k : Nat) :
    (∃ (A : Finset R) (B : Finset L), bipartiteCover J A B ∧ A.card+B.card≤k) ↔
      ∃ X : Finset R, (Finset.univ \ X).card+(neighbors J X).card≤k := by
  constructor
  · rintro ⟨A,B,h,hk⟩
    obtain ⟨X,hX⟩ := cover_to_hall J A B h
    exact ⟨X,hX.trans hk⟩
  · rintro ⟨X,hX⟩
    exact ⟨Finset.univ \ X,neighbors J X,hall_to_cover J X,hX⟩

theorem hall_defect_budget (J : R → L → Prop) [DecidableRel J] (k : Int) :
    (∃ (A : Finset R) (B : Finset L), bipartiteCover J A B ∧ (A.card:Int)+B.card≤k) ↔
      ∃ X : Finset R, (Fintype.card R:Int)-k≤(X.card:Int)-(neighbors J X).card := by
  constructor
  · rintro ⟨A,B,h,hk⟩
    obtain ⟨X,hX⟩ := cover_to_hall J A B h
    have he := Finset.card_sdiff_of_subset (Finset.subset_univ X)
    simp only [Finset.card_univ] at he
    have hcard := Finset.card_le_univ X
    exact ⟨X,by omega⟩
  · rintro ⟨X,hX⟩
    refine ⟨Finset.univ \ X,neighbors J X,hall_to_cover J X,?_⟩
    have he := Finset.card_sdiff_of_subset (Finset.subset_univ X)
    simp only [Finset.card_univ] at he
    have hcard := Finset.card_le_univ X
    omega

end RecursivePerforated.FixedCorner
#print axioms RecursivePerforated.FixedCorner.hall_defect_budget
