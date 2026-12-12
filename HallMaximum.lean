module

public import HallMatching
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace RecursivePerforated.FixedCorner
variable {R L : Type*} [Fintype R] [Fintype L] [DecidableEq R] [DecidableEq L]

def maximumMatching (J : R → L → Prop) (n : Nat) : Prop :=
  (∃ (S : Finset R) (f : R → Option L), partialMatching J S f ∧ S.card=n) ∧
  ∀ (S : Finset R) (f : R → Option L), partialMatching J S f → S.card≤n

theorem attained_deficiency (J : R → L → Prop) [DecidableRel J] :
    ∃ delta : Nat, (∀ X : Finset R, X.card≤(neighbors J X).card+delta) ∧
      ∃ X : Finset R, X.card=(neighbors J X).card+delta := by
  classical
  let P (d : Nat) := ∀ X : Finset R, X.card≤(neighbors J X).card+d
  have he : ∃ d, P d := ⟨Fintype.card R,fun X => by have h := Finset.card_le_univ X; omega⟩
  let d := Nat.find he
  have hd : P d := Nat.find_spec he
  refine ⟨d,hd,?_⟩
  by_cases hz : d=0
  · exact ⟨∅,by simp [hz,neighbors]⟩
  · have hn : ¬ P (d-1) := by
      intro h
      have hh := Nat.find_min' he h
      change d≤d-1 at hh
      omega
    unfold P at hn
    push_neg at hn
    obtain ⟨X,hX⟩ := hn
    have hh := hd X
    exact ⟨X,by omega⟩

theorem matching_exists (J : R → L → Prop) [DecidableRel J] :
    ∃ n, maximumMatching J n := by
  obtain ⟨d,hd,hmax⟩ := attained_deficiency J
  obtain ⟨S,f,A,B,hm,hc,he,_⟩ := exact_matching_cover J d hd hmax
  refine ⟨S.card,⟨S,f,hm,rfl⟩,?_⟩
  intro T g ht
  have h := matching_le_cover J T g ht A B hc
  omega

theorem matching_hall (J : R → L → Prop) [DecidableRel J] (n : Nat)
    (hn : maximumMatching J n) (k : Int) :
    (n:Int)≤k ↔ ∃ X : Finset R, (Fintype.card R:Int)-k≤(X.card:Int)-(neighbors J X).card := by
  obtain ⟨d,hd,hmax⟩ := attained_deficiency J
  obtain ⟨S,f,A,B,hm,hc,he,hs⟩ := exact_matching_cover J d hd hmax
  obtain ⟨T,g,ht,hT⟩ := hn.1
  have h1 := matching_le_cover J T g ht A B hc
  have h2 := hn.2 S f hm
  obtain ⟨X,hX⟩ := hmax
  constructor
  · intro hk
    exact ⟨X,by omega⟩
  · rintro ⟨Y,hY⟩
    have hh := hd Y
    omega
end RecursivePerforated.FixedCorner
#print axioms RecursivePerforated.FixedCorner.matching_exists
#print axioms RecursivePerforated.FixedCorner.matching_hall
