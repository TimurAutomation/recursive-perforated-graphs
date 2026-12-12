module

public import MengerGraph
public import MengerStateBlock1
public import MengerStateBlock2
public import MengerStateBlock3

@[expose] public section

namespace MengerDomination
open scoped BigOperators
set_option maxRecDepth 10000

theorem state_check_all (i : StateIndex) (b : Digit) : stateCheck i b := by
  rcases i with ⟨r,j⟩
  fin_cases r
  · exact row0 j b
  · exact row1 j b
  · exact row2 j b
  · exact row3 j b
  · exact row4 j b
  · exact row5 j b
  · exact row6 j b
  · exact row7 j b
  · exact row8 j b
  · exact row9 j b
  · exact row10 j b
  · exact row11 j b
  · exact row12 j b
  · exact row13 j b
  · exact row14 j b
  · exact row15 j b

theorem reachable_state (n : Nat) (v : Vertex n) : ∃ i : StateIndex, tableState i=stateAt n v := by
  induction n with
  | zero =>
    exact ⟨(0,0),root_state_exact.trans (state_root v).symm⟩
  | succ n ih =>
    change Vertex n × Digit at v
    rcases v with ⟨q,b⟩
    obtain ⟨i,hi⟩ := ih q
    refine ⟨nextIndex i b,?_⟩
    rw [state_step,←hi]
    exact (state_check_all i b).1

theorem all_local_ok (n : Nat) (v : Vertex n) (b : Digit) : localOK (stateAt n v) b := by
  obtain ⟨i,hi⟩ := reachable_state n v
  rw [←hi]
  exact (state_check_all i b).2

end MengerDomination
#print axioms MengerDomination.state_check_all
#print axioms MengerDomination.reachable_state
#print axioms MengerDomination.all_local_ok
