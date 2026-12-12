module

public import MengerMass
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace MengerDomination
open scoped BigOperators
set_option maxHeartbeats 1500000

/-- A directed closed-neighborhood cover. Neighbor symmetry permits
using either incoming or outgoing directions. -/
def closedAt (n : Nat) (v : Vertex n) : Finset (Option (Vertex n)) :=
  insert (some v) (Finset.univ.image (neighbor n v))

def weightOpt (n : Nat) (v : Option (Vertex n)) : Nat :=
  (v.map (weight n)).getD 0

def dominatesSet (n : Nat) (D : Finset (Vertex n)) : Prop :=
  ∀ v, v ∈ D ∨ ∃ u ∈ D, ∃ d : Dir, neighbor n u d=some v

def independentSet (n : Nat) (D : Finset (Vertex n)) : Prop :=
  ∀ v ∈ D, ∀ w ∈ D, ∀ d : Dir, neighbor n v d ≠ some w

theorem image_weight_le {A B : Type*} [DecidableEq B] (s : Finset A) (f : A → B) (w : B → Nat) :
    (∑ b ∈ s.image f, w b) ≤ ∑ a ∈ s, w (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.image_insert,Finset.sum_insert ha]
    by_cases hm : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem hm]
      omega
    · rw [Finset.sum_insert hm]
      omega

theorem insert_weight_le {A : Type*} [DecidableEq A] (a : A) (s : Finset A) (w : A → Nat) :
    (∑ b ∈ insert a s,w b) ≤ w a+∑ b ∈ s,w b := by
  by_cases h : a ∈ s
  · rw [Finset.insert_eq_of_mem h]; omega
  · rw [Finset.sum_insert h]

theorem union_weight_le {A : Type*} [DecidableEq A] (s t : Finset A) (w : A → Nat) :
    (∑ a ∈ s ∪ t,w a) ≤ (∑ a ∈ s,w a)+(∑ a ∈ t,w a) := by
  have h : (∑ a ∈ s ∪ t,w a)+(∑ a ∈ s ∩ t,w a) = (∑ a ∈ s,w a)+(∑ a ∈ t,w a) := Finset.sum_union_inter
  omega

theorem biunion_weight_le {A B : Type*} [DecidableEq B] (s : Finset A) (f : A → Finset B) (w : B → Nat) :
    (∑ b ∈ s.biUnion f,w b) ≤ ∑ a ∈ s, ∑ b ∈ f a,w b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert ha]
    exact (union_weight_le (f a) (s.biUnion f) w).trans (Nat.add_le_add_left ih _)

theorem closed_load_le (n : Nat) (v : Vertex n) :
    (∑ z ∈ closedAt n v,weightOpt n z) ≤ weight n v+∑ d : Dir,weightNeighbor n v d := by
  unfold closedAt
  have h := insert_weight_le (some v) (Finset.univ.image (neighbor n v)) (weightOpt n)
  have h2 := image_weight_le (Finset.univ : Finset Dir) (neighbor n v) (weightOpt n)
  exact h.trans (Nat.add_le_add_left h2 _)

theorem packing_bound (n : Nat) (D : Finset (Vertex n)) (K : Nat)
    (hD : dominatesSet n D)
    (hload : ∀ v : Vertex n, weight n v+∑ d : Dir, weightNeighbor n v d ≤ K) :
    (∑ v : Vertex n,weight n v) ≤ K*D.card := by
  classical
  let U := D.biUnion (closedAt n)
  let S := (Finset.univ : Finset (Vertex n)).image some
  have hsub : S ⊆ U := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
    rcases hD v with hv|⟨u,hu,d,hd⟩
    · exact Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_insert_self _ _⟩
    · exact Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨d,Finset.mem_univ _,hd⟩)⟩
  have hS : (∑ v : Vertex n,weight n v) = ∑ z ∈ S,weightOpt n z := by
    unfold S
    rw [Finset.sum_image]
    · rfl
    · intro a _ b _ hab; exact Option.some.inj hab
  rw [hS]
  calc
    _ ≤ ∑ z ∈ U,weightOpt n z := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ v ∈ D,∑ z ∈ closedAt n v,weightOpt n z := biunion_weight_le D (closedAt n) (weightOpt n)
    _ ≤ ∑ _v ∈ D,K := Finset.sum_le_sum fun v _ => (closed_load_le n v).trans (hload v)
    _ = _ := by simp [Nat.mul_comm]

end MengerDomination
#print axioms MengerDomination.packing_bound
