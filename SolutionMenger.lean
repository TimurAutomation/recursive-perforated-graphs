module

public import MengerSpec
public import MengerExact
public import MengerAdjacency

@[expose] public section

namespace MengerDomination.Specification
open MengerDomination

def push (n : Nat) (D : Finset (Vertex n)) : Finset Point :=
  D.image (coordinates n)
def pull (n : Nat) (D : Finset Point) : Finset (Vertex n) :=
  Finset.univ.filter (fun v => coordinates n v ∈ D)

theorem mem_pull (n : Nat) (D : Finset Point) (v : Vertex n) :
    v ∈ pull n D ↔ coordinates n v ∈ D := by simp [pull]

theorem push_card (n : Nat) (D : Finset (Vertex n)) :
    (push n D).card=D.card := Finset.card_image_of_injective D (coordinates_injective n)

theorem push_admissible (n : Nat) (D : Finset (Vertex n)) : admissible n (push n D) := by
  intro p hp
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
  exact coordinates_valid n v

theorem push_pull (n : Nat) (D : Finset Point) (hD : admissible n D) :
    push n (pull n D)=D := by
  ext p
  constructor
  · intro hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
    exact (mem_pull n D v).mp hv
  · intro hp
    obtain ⟨v,hv⟩ := coordinates_surjective_valid n p (hD p hp)
    exact Finset.mem_image.mpr ⟨v,(mem_pull n D v).mpr (hv.symm ▸ hp),hv⟩

theorem pull_card (n : Nat) (D : Finset Point) (hD : admissible n D) :
    (pull n D).card=D.card := by rw [←push_card, push_pull n D hD]

theorem pull_dominates (n : Nat) (D : Finset Point)
    (hD : admissible n D) (hd : dominates n D) : dominatesSet n (pull n D) := by
  intro v
  rcases hd (coordinates n v) (coordinates_valid n v) with h|⟨q,hq,hr⟩
  · exact Or.inl ((mem_pull n D v).mpr h)
  · obtain ⟨u,hu⟩ := coordinates_surjective_valid n q (hD q hq)
    have hmem : u ∈ pull n D := (mem_pull n D u).mpr (hu.symm ▸ hq)
    have he : manhattan (coordinates n u) (coordinates n v)=1 := by rw [hu]; exact hr
    obtain ⟨d,h⟩ := (original_adjacency n u v).mp he
    exact Or.inr ⟨u,hmem,d,h⟩

theorem push_dominates (n : Nat) (D : Finset (Vertex n))
    (hD : dominatesSet n D) : dominates n (push n D) := by
  intro p hp
  obtain ⟨v,hv⟩ := coordinates_surjective_valid n p hp
  rcases hD v with h|⟨u,hu,d,hd⟩
  · exact Or.inl (Finset.mem_image.mpr ⟨v,h,hv⟩)
  · refine Or.inr ⟨coordinates n u,Finset.mem_image.mpr ⟨u,hu,rfl⟩,?_⟩
    rw [←hv]
    exact (original_adjacency n u v).mpr ⟨d,hd⟩

theorem push_independent (n : Nat) (D : Finset (Vertex n))
    (hD : independentSet n D) : independent (push n D) := by
  intro p hp q hq h
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨d,hd⟩ := (original_adjacency n v w).mp h
  exact hD v hv w hw d hd

theorem main : ∀ n : Nat,
    (∀ D : Finset Point, admissible (n+1) D → dominates (n+1) D → target n≤D.card) ∧
    (∃ D : Finset Point, admissible (n+1) D ∧ dominates (n+1) D ∧ independent D ∧ D.card=target n) := by
  intro n
  obtain ⟨hl,hu⟩ := exact_recursive n
  constructor
  · intro D ha hd
    have h := hl (pull (n+1) D) (pull_dominates _ _ ha hd)
    rw [pull_card _ _ ha] at h
    exact h
  · obtain ⟨D,hd,hi,hcard⟩ := hu
    exact ⟨push (n+1) D,push_admissible _ _,push_dominates _ _ hd,push_independent _ _ hi,
      (push_card _ _).trans hcard⟩

end MengerDomination.Specification
#print axioms MengerDomination.Specification.main
