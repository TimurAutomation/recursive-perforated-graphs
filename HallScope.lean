module

public import HallDual

@[expose] public section

namespace RecursivePerforated.FixedCorner
open RecursivePerforated.Geometry RecursivePerforated.General

theorem reach_free_exact {V : Type*} (arc : V → V → Prop) (U1 U0 : V → Prop)
    (r l : V) (hr : free arc U1 U0 r) (hl : free arc U1 U0 l) :
    Reach arc r l ↔ Reach (fun a b => free arc U1 U0 a ∧ free arc U1 U0 b ∧ arc a b) r l := by
  constructor
  · intro h
    induction h with
    | refl => exact Reach.refl _
    | @step b c h hbc ih =>
      have hb : free arc U1 U0 b := by
        constructor
        · rintro ⟨s,hs,hsb⟩
          exact hl.1 ⟨s,hs,Reach.step hsb hbc⟩
        · rintro ⟨s,hs,hbs⟩
          exact hr.2 ⟨s,hs,reach_trans h hbs⟩
      exact Reach.step (ih hb) ⟨hb,hl,hbc⟩
  · intro h
    induction h with
    | refl => exact Reach.refl _
    | step h ha ih => exact Reach.step (ih ha.1) ha.2.2

noncomputable def junctionCorners (H : Finset Cell) (j : Cell) : Finset Cell := by
  classical
  exact (block H).filter (fun p => cornerResid p ∧ junction p=j)

theorem junction_four (H : Finset Cell) (j : Cell) :
    (junctionCorners H j).card≤4 := by
  classical
  rcases j with ⟨a,b⟩
  let S : Finset Cell := {(3*a-1,3*b-1),(3*a-1,3*b),(3*a,3*b-1),(3*a,3*b)}
  have hs : junctionCorners H (a,b) ⊆ S := by
    rintro ⟨x,y⟩ hp
    unfold junctionCorners at hp
    have hh := (Finset.mem_filter.mp hp).2
    have hx : x=3*a-1 ∨ x=3*a := by
      simp only [cornerResid,junction,Prod.mk.injEq,Prod.fst,Prod.snd] at hh
      omega
    have hy : y=3*b-1 ∨ y=3*b := by
      simp only [cornerResid,junction,Prod.mk.injEq,Prod.fst,Prod.snd] at hh
      omega
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [S]
  have hc : S.card≤4 := by
    unfold S
    calc
      _ ≤ ({(3*a-1,3*b),(3*a,3*b-1),(3*a,3*b)} : Finset Cell).card+1 := Finset.card_insert_le _ _
      _ ≤ (({(3*a,3*b-1),(3*a,3*b)} : Finset Cell).card+1)+1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ (({(3*a,3*b)} : Finset Cell).card+1)+1+1 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by simp
  exact (Finset.card_le_card hs).trans hc

end RecursivePerforated.FixedCorner
#print axioms RecursivePerforated.FixedCorner.reach_free_exact
#print axioms RecursivePerforated.FixedCorner.junction_four
