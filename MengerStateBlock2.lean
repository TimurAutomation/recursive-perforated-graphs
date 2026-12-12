module

public import MengerStates

@[expose] public section

namespace MengerDomination
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
theorem row6 : ∀ i : Fin 20, ∀ b : Digit, stateCheck (6,i) b := by decide +kernel
#print axioms MengerDomination.row6
theorem row7 : ∀ i : Fin 20, ∀ b : Digit, stateCheck (7,i) b := by decide +kernel
#print axioms MengerDomination.row7
theorem row8 : ∀ i : Fin 20, ∀ b : Digit, stateCheck (8,i) b := by decide +kernel
#print axioms MengerDomination.row8
theorem row9 : ∀ i : Fin 20, ∀ b : Digit, stateCheck (9,i) b := by decide +kernel
#print axioms MengerDomination.row9
theorem row10 : ∀ i : Fin 20, ∀ b : Digit, stateCheck (10,i) b := by decide +kernel
#print axioms MengerDomination.row10
end MengerDomination
