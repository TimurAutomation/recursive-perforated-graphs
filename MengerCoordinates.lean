module

public import MengerGraph

@[expose] public section

namespace MengerDomination
set_option maxRecDepth 10000

theorem coordinates_injective (n : Nat) : Function.Injective (coordinates n) := by
  induction n with
  | zero =>
    intro v w _
    change Unit at v w
    exact Subsingleton.elim v w
  | succ n ih =>
    intro v w h
    change Vertex n × Digit at v w
    rcases v with ⟨p,b⟩
    rcases w with ⟨q,c⟩
    obtain ⟨bu,bv,bt⟩ := digit_bounds b
    obtain ⟨cu,cv,ct⟩ := digit_bounds c
    have hx := congrArg Prod.fst h
    have hy := congrArg (fun x => x.2.1) h
    have hz := congrArg (fun x => x.2.2) h
    change 3*(coordinates n p).1+(xyz b).1 = 3*(coordinates n q).1+(xyz c).1 at hx
    change 3*(coordinates n p).2.1+(xyz b).2.1 = 3*(coordinates n q).2.1+(xyz c).2.1 at hy
    change 3*(coordinates n p).2.2+(xyz b).2.2 = 3*(coordinates n q).2.2+(xyz c).2.2 at hz
    have hp : coordinates n p = coordinates n q := by
      apply Prod.ext
      · omega
      · apply Prod.ext <;> omega
    have hb : xyz b = xyz c := by
      apply Prod.ext
      · omega
      · apply Prod.ext <;> omega
    exact Prod.ext (ih hp) (digit_injective b c hb)

theorem coordinates_surjective_valid (n : Nat) (p : Nat × Nat × Nat)
    (hp : valid n p) : ∃ v : Vertex n, coordinates n v=p := by
  induction n generalizing p with
  | zero =>
    exact ⟨(),hp.symm⟩
  | succ n ih =>
    rcases p with ⟨x,y,z⟩
    change allowed (x%3) (y%3) (z%3) ∧ valid n (x/3,y/3,z/3) at hp
    obtain ⟨q,hq⟩ := ih _ hp.2
    obtain ⟨b,hb⟩ := (digits_exact ⟨x%3,by omega⟩ ⟨y%3,by omega⟩ ⟨z%3,by omega⟩).mp hp.1
    refine ⟨(q,b),?_⟩
    change (3*(coordinates n q).1+(xyz b).1,3*(coordinates n q).2.1+(xyz b).2.1,
      3*(coordinates n q).2.2+(xyz b).2.2) = (x,y,z)
    rw [hq]
    change xyz b = (x%3,y%3,z%3) at hb
    rw [hb]
    apply Prod.ext
    · simp only [Prod.fst]; omega
    · apply Prod.ext <;> simp only [Prod.fst,Prod.snd] <;> omega

/-- All and only literal valid coordinate triples, with no duplicate words. -/
theorem coordinate_bijection (n : Nat) :
    Function.Injective (coordinates n) ∧
    ∀ p : Nat × Nat × Nat, valid n p ↔ ∃ v : Vertex n, coordinates n v=p := by
  refine ⟨coordinates_injective n,?_⟩
  intro p
  constructor
  · exact coordinates_surjective_valid n p
  · rintro ⟨v,rfl⟩
    exact coordinates_valid n v

end MengerDomination
#print axioms MengerDomination.coordinate_bijection
