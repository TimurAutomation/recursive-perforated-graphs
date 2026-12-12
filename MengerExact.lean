module

public import MengerClosure
public import MengerPacking

@[expose] public section

namespace MengerDomination
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def optimum (n : Nat) : Nat := if n=0 then 6 else 4*20^n+4
def loadScale (n : Nat) : Nat := if n=0 then 5 else 12

theorem scale_at (n : Nat) (v : Vertex n) : scaleFor (classAt n v)=loadScale n := by
  cases n with
  | zero => rfl
  | succ n =>
    have h := good_bound _ (class_good n v)
    have hn : classAt (n+1) v ≠ rootClass := by unfold rootClass; omega
    simp [scaleFor,loadScale,hn]

theorem vertex_local (n : Nat) (v : Vertex (n+1)) :
    (weight (n+1) v+∑ d : Dir,weightNeighbor (n+1) v d ≤ loadScale n) ∧
    (selected (n+1) v=true ∨ ∃ d : Dir, selectedNeighbor (n+1) v d=true) ∧
    (selected (n+1) v=true → ∀ d : Dir,selectedNeighbor (n+1) v d=false) := by
  change Vertex n × Digit at v
  rcases v with ⟨q,b⟩
  have h := all_local_ok n q b
  unfold localOK localLoad at h
  simp only [weight_neighbor,selected_neighbor]
  rw [state_center,scale_at] at h
  exact h

def chosenSet (n : Nat) : Finset (Vertex n) :=
  Finset.univ.filter (fun v => selected n v = true)

theorem mem_chosen (n : Nat) (v : Vertex n) :
    v ∈ chosenSet n ↔ selected n v=true := by simp [chosenSet]

theorem chosen_dominates (n : Nat) : dominatesSet (n+1) (chosenSet (n+1)) := by
  intro v
  rcases (vertex_local n v).2.1 with h|⟨d,h⟩
  · exact Or.inl ((mem_chosen _ _).mpr h)
  · unfold selectedNeighbor at h
    cases hn : neighbor (n+1) v d with
    | none => simp [hn] at h
    | some w =>
      have hw : selected (n+1) w=true := by simpa [hn] using h
      exact Or.inr ⟨w,(mem_chosen _ _).mpr hw,opposite d,neighbor_reverse _ _ _ _ hn⟩

theorem chosen_independent (n : Nat) : independentSet (n+1) (chosenSet (n+1)) := by
  intro v hv w hw d hn
  have h := (vertex_local n v).2.2 ((mem_chosen _ _).mp hv) d
  unfold selectedNeighbor at h
  rw [hn] at h
  have ht := (mem_chosen _ _).mp hw
  simp [ht] at h

theorem chosen_card_sum (n : Nat) :
    (chosenSet n).card=∑ v : Vertex n,(selected n v).toNat := by
  classical
  unfold chosenSet
  calc
    _ = ∑ _v ∈ (Finset.univ.filter (fun v : Vertex n => selected n v=true)), (1:Nat) := by simp
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      cases h : selected n v <;> simp [h]

theorem chosen_exact (n : Nat) : (chosenSet (n+1)).card=optimum n := by
  rw [chosen_card_sum]
  cases n with
  | zero => exact selected_count_base
  | succ n => simpa [optimum] using selected_count_exact n

theorem universal_lower (n : Nat) (D : Finset (Vertex (n+1)))
    (hD : dominatesSet (n+1) D) : optimum n≤D.card := by
  have h := packing_bound (n+1) D (loadScale n) hD (fun v => (vertex_local n v).1)
  cases n with
  | zero =>
    rw [weight_mass_base] at h
    simp [loadScale,optimum] at h ⊢
    omega
  | succ n =>
    rw [weight_mass_exact n] at h
    simp only [loadScale,optimum,Nat.succ_ne_zero,if_false] at h ⊢
    omega

theorem exact_recursive (n : Nat) :
    (∀ D : Finset (Vertex (n+1)), dominatesSet (n+1) D → optimum n≤D.card) ∧
    (∃ D : Finset (Vertex (n+1)), dominatesSet (n+1) D ∧ independentSet (n+1) D ∧ D.card=optimum n) :=
  ⟨universal_lower n,chosenSet (n+1),chosen_dominates n,chosen_independent n,chosen_exact n⟩

end MengerDomination
#print axioms MengerDomination.exact_recursive
