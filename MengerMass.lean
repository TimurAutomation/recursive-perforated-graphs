module

public import MengerGraph

@[expose] public section

namespace MengerDomination
open scoped BigOperators
set_option maxRecDepth 10000

/-- Valid class codes: absent excluded, endpoint/residue categories
as in the original weighted construction. -/
def goodClass (c : Nat) : Prop := c>0 ∧ cx c≤4 ∧ cy c≤2 ∧ cz c≤2

instance (c : Nat) : Decidable (goodClass c) := by unfold goodClass; infer_instance

theorem refine_good (c : Nat) (b : Digit) (hc:c≠0) : goodClass (refineClass c b) := by
  obtain ⟨hu,hv,ht⟩ := digit_bounds b
  rcases h : xyz b with ⟨u,v,t⟩
  rw [h] at hu hv ht
  simp only [refineClass,h,hc,if_false]
  unfold goodClass cx cy cz encodeClass axisRefine
  split_ifs <;> omega

theorem class_good (n : Nat) (v : Vertex (n+1)) : goodClass (classAt (n+1) v) := by
  induction n with
  | zero =>
    change Vertex 0 × Digit at v
    exact refine_good rootClass v.2 (by decide)
  | succ n ih =>
    change Vertex (n+1) × Digit at v
    have hc := (ih v.1).1
    exact refine_good (classAt (n+1) v.1) v.2 (by omega)

theorem good_bound (c : Nat) (hc:goodClass c) : c<96 := by
  unfold goodClass cx cy cz at hc
  omega

def gbit (c : Nat) : Nat := (globalClass c).toNat
def obit (c : Nat) : Nat := (oddGlobal c).toNat

/-- Total excess weight in one block relative to the 48 baseline. -/
def delta (c : Nat) : Int :=
  if lineClass c then if cx c≤1 then 0 else if cx c=3 then 12 else -6 else 0

def mass (c : Nat) : Nat := ∑ b : Digit, weightFor c b
def selectCount (c : Nat) : Nat := ∑ b : Digit, (chosenFor c b).toNat
def globalChildren (c : Nat) : Nat := ∑ b : Digit, gbit (refineClass c b)
def oddChildren (c : Nat) : Nat := ∑ b : Digit, obit (refineClass c b)
def deltaChildren (c : Nat) : Int := ∑ b : Digit, delta (refineClass c b)

theorem base_mass : mass rootClass=28 := by decide
theorem base_selected : selectCount rootClass=6 := by decide
theorem base_globals : globalChildren rootClass=8 := by decide
theorem base_odds : oddChildren rootClass=4 := by decide
theorem base_delta : deltaChildren rootClass=48 := by decide

/-- Five exact local identities. These are sufficient for every
level's cardinality and mass; no level-size interpolation. -/
def massOK (c : Nat) : Prop :=
  goodClass c → (mass c:Int)=48+delta c ∧
    selectCount c=4+obit c ∧ globalChildren c=gbit c ∧
    oddChildren c=obit c ∧ deltaChildren c=6*(gbit c:Int)
instance (c : Nat) : Decidable (massOK c) := by unfold massOK; infer_instance

theorem class_mass_facts : ∀ c : Fin 96, massOK c.val := by decide +kernel

theorem mass_facts (c : Nat) (hc:goodClass c) :
    (mass c:Int)=48+delta c ∧ selectCount c=4+obit c ∧
      globalChildren c=gbit c ∧ oddChildren c=obit c ∧
      deltaChildren c=6*(gbit c:Int) :=
  class_mass_facts ⟨c,good_bound c hc⟩ hc

/-- Rewrite any sum on a recursive vertex type as the sum over parents
and the 20 legal digits. -/
theorem sum_vertex_succ {R : Type*} [AddCommMonoid R] (n : Nat) (f : Vertex (n+1) → R) :
    (∑ v : Vertex (n+1), f v) = ∑ q : Vertex n, ∑ b : Digit, f (q,b) := by
  let g : Vertex n × Digit → R := fun p => f p
  change (∑ v : Vertex n × Digit, g v) = ∑ q : Vertex n, ∑ b : Digit, g (q,b)
  exact Finset.sum_product (Finset.univ : Finset (Vertex n)) (Finset.univ : Finset Digit) g

theorem global_count (n : Nat) :
    (∑ v : Vertex (n+1), gbit (classAt (n+1) v))=8 := by
  induction n with
  | zero =>
    rw [sum_vertex_succ]
    change (∑ q : Unit, globalChildren rootClass)=8
    simp [base_globals]
  | succ n ih =>
    rw [sum_vertex_succ]
    change (∑ q : Vertex (n+1), globalChildren (classAt (n+1) q))=8
    rw [←ih]
    apply Finset.sum_congr rfl
    intro q _
    exact (mass_facts _ (class_good n q)).2.2.1

theorem odd_count (n : Nat) :
    (∑ v : Vertex (n+1), obit (classAt (n+1) v))=4 := by
  induction n with
  | zero =>
    rw [sum_vertex_succ]
    change (∑ q : Unit, oddChildren rootClass)=4
    simp [base_odds]
  | succ n ih =>
    rw [sum_vertex_succ]
    change (∑ q : Vertex (n+1), oddChildren (classAt (n+1) q))=4
    rw [←ih]
    apply Finset.sum_congr rfl
    intro q _
    exact (mass_facts _ (class_good n q)).2.2.2.1

theorem delta_count (n : Nat) :
    (∑ v : Vertex (n+1), delta (classAt (n+1) v))=48 := by
  cases n with
  | zero =>
    rw [sum_vertex_succ]
    change (∑ q : Unit, deltaChildren rootClass)=48
    simp [base_delta]
  | succ n =>
    rw [sum_vertex_succ]
    change (∑ q : Vertex (n+1), deltaChildren (classAt (n+1) q))=48
    calc
      _ = ∑ q : Vertex (n+1), 6*(gbit (classAt (n+1) q):Int) := by
        apply Finset.sum_congr rfl
        intro q _
        exact (mass_facts _ (class_good n q)).2.2.2.2
      _ = 48 := by
        rw [← Finset.mul_sum,← Nat.cast_sum,global_count]
        norm_num

theorem weight_mass_base : (∑ v : Vertex 1, weight 1 v)=28 := by
  rw [sum_vertex_succ]
  change (∑ q : Unit, mass rootClass)=28
  simp [base_mass]

theorem selected_count_base : (∑ v : Vertex 1, (selected 1 v).toNat)=6 := by
  rw [sum_vertex_succ]
  change (∑ q : Unit, selectCount rootClass)=6
  simp [base_selected]

theorem weight_mass_exact (n : Nat) :
    (∑ v : Vertex (n+2), weight (n+2) v)=48*20^(n+1)+48 := by
  rw [sum_vertex_succ]
  change (∑ q : Vertex (n+1), mass (classAt (n+1) q))=_
  have h : (∑ q : Vertex (n+1), (mass (classAt (n+1) q):Int)) =
      (48:Int)*20^(n+1)+48 := by
    calc
      _ = ∑ q : Vertex (n+1), (48+delta (classAt (n+1) q)) := by
        apply Finset.sum_congr rfl
        intro q _
        exact (mass_facts _ (class_good n q)).1
      _ = _ := by
        simp [Finset.sum_add_distrib,delta_count,vertex_card,nsmul_eq_mul,mul_comm]
  exact_mod_cast h

theorem selected_count_exact (n : Nat) :
    (∑ v : Vertex (n+2), (selected (n+2) v).toNat)=4*20^(n+1)+4 := by
  rw [sum_vertex_succ]
  change (∑ q : Vertex (n+1), selectCount (classAt (n+1) q))=_
  calc
    _ = ∑ q : Vertex (n+1), (4+obit (classAt (n+1) q)) := by
      apply Finset.sum_congr rfl
      intro q _
      exact (mass_facts _ (class_good n q)).2.1
    _ = _ := by simp [Finset.sum_add_distrib,odd_count,vertex_card,mul_comm]

end MengerDomination
#print axioms MengerDomination.global_count
#print axioms MengerDomination.delta_count
#print axioms MengerDomination.weight_mass_exact
#print axioms MengerDomination.selected_count_exact
