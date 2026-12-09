import MengerSpec
namespace M19.Spec
-- Independent statement oracle, not imported by the solution.
theorem main : ∀ n : Nat,
    (∀ D : Finset Point, admissible (n+1) D → dominates (n+1) D → target n≤D.card) ∧
    (∃ D : Finset Point, admissible (n+1) D ∧ dominates (n+1) D ∧ independent D ∧ D.card=target n) := by
  sorry
end M19.Spec
