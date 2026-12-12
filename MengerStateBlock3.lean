module

public import MengerStates

@[expose] public section

namespace MengerDomination
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
theorem row11 : ∀ i : Fin 20, ∀ b : Digit, stateCheck (11,i) b := by decide +kernel
#print axioms MengerDomination.row11
theorem row12 : ∀ i : Fin 20, ∀ b : Digit, stateCheck (12,i) b := by decide +kernel
#print axioms MengerDomination.row12
theorem row13 : ∀ i : Fin 20, ∀ b : Digit, stateCheck (13,i) b := by decide +kernel
#print axioms MengerDomination.row13
theorem row14 : ∀ i : Fin 20, ∀ b : Digit, stateCheck (14,i) b := by decide +kernel
#print axioms MengerDomination.row14
theorem row15 : ∀ i : Fin 20, ∀ b : Digit, stateCheck (15,i) b := by decide +kernel
#print axioms MengerDomination.row15
end MengerDomination
