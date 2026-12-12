module

public import HallBudget
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Sum

@[expose] public section

namespace RecursivePerforated.FixedCorner
variable {R L : Type*} [Fintype R] [Fintype L] [DecidableEq R] [DecidableEq L]

def partialMatching (J : R → L → Prop) (S : Finset R) (f : R → Option L) : Prop :=
  (∀ r ∈ S, ∃ l, f r=some l ∧ J r l) ∧ Set.InjOn f (↑S : Set R)

theorem matching_le_cover (J : R → L → Prop) (S : Finset R) (f : R → Option L)
    (hm : partialMatching J S f) (A : Finset R) (B : Finset L) (hc : bipartiteCover J A B) :
    S.card≤A.card+B.card := by
  classical
  let T := S \ A
  have hsub : T.image f⊆B.image some := by
    intro z hz
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hz
    have hr' := Finset.mem_sdiff.mp hr
    obtain ⟨l,hl,hJ⟩ := hm.1 r hr'.1
    exact Finset.mem_image.mpr ⟨l,(hc r l hJ).resolve_left hr'.2,hl.symm⟩
  have hinj : Set.InjOn f (↑T : Set R) := by
    intro a ha b hb h
    exact hm.2 (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 h
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj,Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h)] at hcard
  have he := Finset.card_sdiff_add_card_inter S A
  have hi := Finset.card_le_card (Finset.inter_subset_right : S∩A⊆A)
  change (S \ A).card ≤ B.card at hcard
  omega

/-- Hall's library theorem with delta dummy left vertices gives a
partial matching missing at most delta right vertices. -/
theorem hall_partial_matching (J : R → L → Prop) [DecidableRel J] (delta : Nat)
    (hdef : ∀ X : Finset R, X.card ≤ (neighbors J X).card+delta) :
    ∃ (S : Finset R) (f : R → Option L), partialMatching J S f ∧
      Fintype.card R ≤ S.card+delta := by
  classical
  let family (r : R) : Finset (L ⊕ Fin delta) :=
    (Finset.univ.filter (J r)).disjSum Finset.univ
  have hh (X : Finset R) : X.card≤(X.biUnion family).card := by
    by_cases hX : X.Nonempty
    · have hsub : (neighbors J X).disjSum (Finset.univ : Finset (Fin delta)) ⊆ X.biUnion family := by
        intro z hz
        cases z with
        | inl l =>
          have hl := Finset.inl_mem_disjSum.mp hz
          obtain ⟨r,hr,hJ⟩ := (mem_neighbors J X l).mp hl
          exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.inl_mem_disjSum.mpr (by simp [hJ])⟩
        | inr d =>
          obtain ⟨r,hr⟩ := hX
          exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)⟩
      have h := Finset.card_le_card hsub
      rw [Finset.card_disjSum,Finset.card_univ,Fintype.card_fin] at h
      exact (hdef X).trans h
    · have he : X=∅ := Finset.not_nonempty_iff_eq_empty.mp hX
      simp [he]
  obtain ⟨g,hg,hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' family).mp hh
  let f (r : R) : Option L := match g r with | Sum.inl l => some l | Sum.inr _ => none
  let S := Finset.univ.filter (fun r => (f r).isSome=true)
  have hm : partialMatching J S f := by
    constructor
    · intro r hr
      have ht := (Finset.mem_filter.mp hr).2
      cases hgr : g r with
      | inl l =>
        have he := hmem r
        rw [hgr] at he
        have hj := Finset.inl_mem_disjSum.mp he
        exact ⟨l,by simp [f,hgr],by simpa using (Finset.mem_filter.mp hj).2⟩
      | inr d => simp [f,hgr] at ht
    · intro r hr q hq he
      have hr' := (Finset.mem_filter.mp hr).2
      have hq' := (Finset.mem_filter.mp hq).2
      cases hgr : g r <;> cases hgq : g q <;> simp [f,hgr,hgq] at hr' hq' he
      exact hg (by rw [hgr,hgq,he])
  let T := (Finset.univ : Finset R) \ S
  have hsub : T.image g ⊆ (∅ : Finset L).disjSum (Finset.univ : Finset (Fin delta)) := by
    intro z hz
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hz
    have hn := (Finset.mem_sdiff.mp hr).2
    cases hgr : g r with
    | inl l => exact False.elim (hn (by simp [S,f,hgr]))
    | inr d => simp
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hg,Finset.card_disjSum] at hc
  simp at hc
  have he := Finset.card_sdiff_of_subset (Finset.subset_univ S)
  simp only [Finset.card_univ] at he
  have hle := Finset.card_le_univ S
  change (Finset.univ \ S).card ≤ delta at hc
  exact ⟨S,f,hm,by omega⟩

/-- When delta is attained maximal Hall deficiency, the Hall cover and
matching witness have equal cardinality. No matching algorithm is trusted. -/
theorem exact_matching_cover (J : R → L → Prop) [DecidableRel J] (delta : Nat)
    (hdef : ∀ X : Finset R, X.card ≤ (neighbors J X).card+delta)
    (hmax : ∃ X : Finset R, X.card=(neighbors J X).card+delta) :
    ∃ (S : Finset R) (f : R → Option L) (A : Finset R) (B : Finset L),
      partialMatching J S f ∧ bipartiteCover J A B ∧
      S.card=A.card+B.card ∧ S.card+delta=Fintype.card R := by
  obtain ⟨X,hX⟩ := hmax
  obtain ⟨S,f,hm,hsize⟩ := hall_partial_matching J delta hdef
  let A := (Finset.univ : Finset R) \ X
  let B := neighbors J X
  have hc := hall_to_cover J X
  have hle := matching_le_cover J S f hm A B hc
  have he := Finset.card_sdiff_of_subset (Finset.subset_univ X)
  simp only [Finset.card_univ] at he
  have hcard := Finset.card_le_univ X
  exact ⟨S,f,A,B,hm,hc,by dsimp [A,B] at *; omega,by dsimp [A,B] at *; omega⟩

end RecursivePerforated.FixedCorner
#print axioms RecursivePerforated.FixedCorner.exact_matching_cover
