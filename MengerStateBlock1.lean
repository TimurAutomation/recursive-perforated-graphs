module

public import MengerStates

@[expose] public section

namespace MengerDomination
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
theorem row1 : ∀ i : Fin 20, ∀ b : Digit, stateCheck (1,i) b := by decide +kernel
#print axioms MengerDomination.row1
theorem row2 : ∀ i : Fin 20, ∀ b : Digit, stateCheck (2,i) b := by decide +kernel
#print axioms MengerDomination.row2
theorem row3 : ∀ i : Fin 20, ∀ b : Digit, stateCheck (3,i) b := by decide +kernel
#print axioms MengerDomination.row3
theorem row4 : ∀ i : Fin 20, ∀ b : Digit, stateCheck (4,i) b := by decide +kernel
#print axioms MengerDomination.row4
theorem row5 : ∀ i : Fin 20, ∀ b : Digit, stateCheck (5,i) b := by decide +kernel
#print axioms MengerDomination.row5
end MengerDomination
