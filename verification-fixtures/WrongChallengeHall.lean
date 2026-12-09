import HallDualSpec
-- Independently stated theorem about all original finite masks and all budgets.
namespace RecursivePerforated.FixedCorner.Specification
open RecursivePerforated.Geometry RecursivePerforated.General RecursivePerforated.FixedCorner
theorem main :
    (∀ H C : Finset Cell, ∀ i : Bool, ∀ k : Int, hasLabel H C i k → labelHall H C i k) ∧
    (∀ H C : Finset Cell, ∀ i : Bool, ∀ k : Int, minimum (hasLabel H C i) k ↔ matchingCost H C i k) ∧
    (∀ H : Finset Cell, ∀ i : Bool, ∀ k : Int, origBudget H i k ↔ hallBudget H i k) ∧
    (∀ H : Finset Cell, ∀ i : Bool, ∀ k : Int, minimum (origBudget H i) k ↔ globalOpt H i k) ∧
    (∀ H : Finset Cell, ∀ i : Bool, ∃ k : Int, globalOpt H i k) ∧
    (∀ H : Finset Cell, ∀ g j : Int, globalOpt H false g → globalOpt H true j →
      g≤j ∧
      (∀ C a b, labelOpt H C false a → labelOpt H C true b →
        g≤a ∧ a≤b ∧ j-g≤(a-g)+(b-a)) ∧
      (∃ C a b, labelOpt H C false a ∧ labelOpt H C true b ∧ j-g=(a-g)+(b-a)) ∧
      (g=j ↔ ∃ C, labelOpt H C false g ∧ labelOpt H C true g)) := by

  sorry
end RecursivePerforated.FixedCorner.Specification
