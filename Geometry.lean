module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section


namespace RecursivePerforated.Geometry

abbrev Cell := Int × Int

def offsets : Finset Cell :=
  {(0,0),(1,0),(2,0),(2,1),(2,2),(1,2),(0,2),(0,1)}

def refineCell (p : Cell × Cell) : Cell :=
  (3*p.1.1+p.2.1,3*p.1.2+p.2.2)

def cells : Nat → Finset Cell
  | 0 => {(0,0)}
  | n+1 => ((cells n) ×ˢ offsets).image refineCell

def adjacent (p q : Cell) : Prop :=
  (p.2=q.2 ∧ (p.1+1=q.1 ∨ q.1+1=p.1)) ∨
  (p.1=q.1 ∧ (p.2+1=q.2 ∨ q.2+1=p.2))

def dominates (n : Nat) (D : Finset Cell) : Prop :=
  ∀ p ∈ cells n, ∃ q ∈ D, p=q ∨ adjacent p q

def independent (D : Finset Cell) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, ¬ adjacent p q

def valid : Nat → Int → Int → Prop
  | 0, x, y => x=0 ∧ y=0
  | n+1, x, y => valid n (x/3) (y/3) ∧ ¬ (x%3=1 ∧ y%3=1)

theorem mem_offsets (x y : Int) :
    (x,y) ∈ offsets ↔ 0≤x ∧ x<3 ∧ 0≤y ∧ y<3 ∧ ¬(x=1 ∧ y=1) := by
  simp [offsets, Prod.mk.injEq]
  omega

theorem mem_cells (n : Nat) (x y : Int) : (x,y) ∈ cells n ↔ valid n x y := by
  induction n generalizing x y with
  | zero => simp [cells, valid]
  | succ n ih =>
    constructor
    · intro h
      change (x,y) ∈ ((cells n) ×ˢ offsets).image refineCell at h
      obtain ⟨⟨⟨a,b⟩,⟨u,v⟩⟩, hp, he⟩ := Finset.mem_image.mp h
      obtain ⟨hc,ho⟩ := Finset.mem_product.mp hp
      have hh := (mem_offsets u v).mp ho
      have hv := (ih a b).mp hc
      change (3*a+u,3*b+v)=(x,y) at he
      have ex := congrArg Prod.fst he
      have ey := congrArg Prod.snd he
      dsimp at ex ey
      have hx : x/3=a := by omega
      have hy : y/3=b := by omega
      have rx : x%3=u := by omega
      have ry : y%3=v := by omega
      simp only [valid, hx, hy, rx, ry]
      exact ⟨hv,hh.2.2.2.2⟩
    · intro h
      change valid n (x/3) (y/3) ∧ ¬(x%3=1 ∧ y%3=1) at h
      change (x,y) ∈ ((cells n) ×ˢ offsets).image refineCell
      apply Finset.mem_image.mpr
      refine ⟨((x/3,y/3),(x%3,y%3)), Finset.mem_product.mpr ⟨(ih _ _).mpr h.1, (mem_offsets _ _).mpr ?_⟩, ?_⟩
      · exact ⟨by omega, by omega, by omega, by omega, h.2⟩
      · change (3*(x/3)+x%3,3*(y/3)+y%3)=(x,y)
        congr 1 <;> omega

theorem valid_bounds (n : Nat) (x y : Int) (h : valid n x y) :
    0≤x ∧ x<3^n ∧ 0≤y ∧ y<3^n := by
  induction n generalizing x y with
  | zero =>
    simp [valid] at h
    obtain ⟨rfl,rfl⟩ := h
    decide
  | succ n ih =>
    change valid n (x/3) (y/3) ∧ _ at h
    have hb := ih _ _ h.1
    rw [pow_succ]
    omega

theorem valid_predecessor (n : Nat) (x y : Int) (h : valid n x y)
    (hne : x≠0 ∨ y≠0) : valid n (x-1) y ∨ valid n x (y-1) := by
  induction n generalizing x y with
  | zero => simp [valid] at h; omega
  | succ n ih =>
    change valid n (x/3) (y/3) ∧ ¬(x%3=1 ∧ y%3=1) at h
    change (valid n ((x-1)/3) (y/3) ∧ ¬((x-1)%3=1 ∧ y%3=1)) ∨
      (valid n (x/3) ((y-1)/3) ∧ ¬(x%3=1 ∧ (y-1)%3=1))
    by_cases hx : x%3>0
    · by_cases hf : (x-1)%3=1 ∧ y%3=1
      · right
        have eq : (y-1)/3=y/3 := by omega
        rw [eq]
        exact ⟨h.1,by omega⟩
      · left
        have eq : (x-1)/3=x/3 := by omega
        rw [eq]
        exact ⟨h.1,hf⟩
    · by_cases hy : y%3>0
      · right
        have eq : (y-1)/3=y/3 := by omega
        rw [eq]
        exact ⟨h.1,by omega⟩
      · have hn : x/3≠0 ∨ y/3≠0 := by omega
        rcases ih _ _ h.1 hn with hl | hr
        · left
          have eq : (x-1)/3=x/3-1 := by omega
          rw [eq]
          exact ⟨hl,by omega⟩
        · right
          have eq : (y-1)/3=y/3-1 := by omega
          rw [eq]
          exact ⟨hr,by omega⟩

theorem valid_successor (n : Nat) (x y : Int) (h : valid n x y)
    (hne : x≠3^n-1 ∨ y≠3^n-1) : valid n (x+1) y ∨ valid n x (y+1) := by
  induction n generalizing x y with
  | zero => simp [valid] at h; simp at hne; omega
  | succ n ih =>
    change valid n (x/3) (y/3) ∧ ¬(x%3=1 ∧ y%3=1) at h
    change (valid n ((x+1)/3) (y/3) ∧ ¬((x+1)%3=1 ∧ y%3=1)) ∨
      (valid n (x/3) ((y+1)/3) ∧ ¬(x%3=1 ∧ (y+1)%3=1))
    by_cases hx : x%3<2
    · by_cases hf : (x+1)%3=1 ∧ y%3=1
      · right
        have eq : (y+1)/3=y/3 := by omega
        rw [eq]
        exact ⟨h.1,by omega⟩
      · left
        have eq : (x+1)/3=x/3 := by omega
        rw [eq]
        exact ⟨h.1,hf⟩
    · by_cases hy : y%3<2
      · right
        have eq : (y+1)/3=y/3 := by omega
        rw [eq]
        exact ⟨h.1,by omega⟩
      · rw [pow_succ] at hne
        have hn : x/3≠3^n-1 ∨ y/3≠3^n-1 := by omega
        rcases ih _ _ h.1 hn with hl | hr
        · left
          have eq : (x+1)/3=x/3+1 := by omega
          rw [eq]
          exact ⟨hl,by omega⟩
        · right
          have eq : (y+1)/3=y/3+1 := by omega
          rw [eq]
          exact ⟨hr,by omega⟩

theorem refine_inj (s t : Finset Cell) (ht : ∀ p ∈ t, 0≤p.1 ∧ p.1<3 ∧ 0≤p.2 ∧ p.2<3) :
    Set.InjOn refineCell (↑(s ×ˢ t)) := by
  intro p hp q hq eq
  obtain ⟨⟨a,b⟩,⟨u,v⟩⟩ := p
  obtain ⟨⟨c,d⟩,⟨w,z⟩⟩ := q
  have hu := ht _ (Finset.mem_product.mp (Finset.mem_coe.mp hp)).2
  have hw := ht _ (Finset.mem_product.mp (Finset.mem_coe.mp hq)).2
  change (3*a+u,3*b+v)=(3*c+w,3*d+z) at eq
  have ex := congrArg Prod.fst eq
  have ey := congrArg Prod.snd eq
  dsimp at ex ey hu hw
  have h1 : a=c := by omega
  have h2 : b=d := by omega
  have h3 : u=w := by omega
  have h4 : v=z := by omega
  simp [h1,h2,h3,h4]

theorem cells_card (n : Nat) : (cells n).card = 8^n := by
  induction n with
  | zero => simp [cells]
  | succ n ih =>
    change (((cells n) ×ˢ offsets).image refineCell).card = _
    rw [Finset.card_image_of_injOn (refine_inj _ _ (by
      intro p hp
      exact ⟨((mem_offsets _ _).mp hp).1,((mem_offsets _ _).mp hp).2.1,
             ((mem_offsets _ _).mp hp).2.2.1,((mem_offsets _ _).mp hp).2.2.2.1⟩)),
      Finset.card_product, ih, pow_succ]
    have hc : offsets.card = 8 := by decide
    rw [hc]

def diagonalOffsets : Finset Cell := {(0,2),(2,0)}

def diagonal (m : Nat) : Finset Cell :=
  ((cells m) ×ˢ diagonalOffsets).image refineCell

theorem diagonal_card (m : Nat) : (diagonal m).card = 2*8^m := by
  unfold diagonal
  rw [Finset.card_image_of_injOn (refine_inj _ _ (by
    intro p hp
    rcases p with ⟨a,b⟩
    simp [diagonalOffsets, Prod.mk.injEq] at hp
    omega)), Finset.card_product, cells_card]
  have hc : diagonalOffsets.card = 2 := by decide
  rw [hc]
  omega

theorem diagonal_mem (m : Nat) (x y : Int) :
    (x,y) ∈ diagonal m ↔ valid m (x/3) (y/3) ∧
       ((x%3=0 ∧ y%3=2) ∨ (x%3=2 ∧ y%3=0)) := by
  unfold diagonal
  constructor
  · intro h
    obtain ⟨⟨⟨a,b⟩,⟨u,v⟩⟩,hp,he⟩ := Finset.mem_image.mp h
    obtain ⟨hc,ho⟩ := Finset.mem_product.mp hp
    have hv := (mem_cells _ _ _).mp hc
    simp [diagonalOffsets,Prod.mk.injEq] at ho
    change (3*a+u,3*b+v)=(x,y) at he
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    dsimp at ex ey
    have hx : x/3=a := by omega
    have hy : y/3=b := by omega
    rw [hx,hy]
    exact ⟨hv,by omega⟩
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨((x/3,y/3),(x%3,y%3)), Finset.mem_product.mpr ⟨(mem_cells _ _ _).mpr h.1,?_⟩,?_⟩
    · simpa [diagonalOffsets,Prod.mk.injEq] using h.2
    · change (3*(x/3)+x%3,3*(y/3)+y%3)=(x,y)
      congr 1 <;> omega

theorem valid_zero (n : Nat) : valid n 0 0 := by
  induction n with
  | zero => simp [valid]
  | succ n ih => simpa [valid] using ih

theorem valid_far (n : Nat) : valid n (3^n-1) (3^n-1) := by
  induction n with
  | zero => simp [valid]
  | succ n ih =>
    change valid n ((3^(n+1)-1)/3) ((3^(n+1)-1)/3) ∧ _
    rw [pow_succ]
    have eq : ((3:Int)^n*3-1)/3=3^n-1 := by omega
    rw [eq]
    exact ⟨ih,by omega⟩

theorem three_pos (m : Nat) : 0 < (3:Int)^m := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ]; omega

def cover (m : Nat) : Finset Cell :=
  insert (0,0) (insert (3^(m+1)-1,3^(m+1)-1) (diagonal m))

theorem cover_card (m : Nat) : (cover m).card = 2*8^m+2 := by
  have hpos : 0 < (3:Int)^m := three_pos m
  have hf : (3^(m+1)-1,3^(m+1)-1) ∉ diagonal m := by
    intro h
    have h := (diagonal_mem _ _ _).mp h
    rw [pow_succ] at h
    omega
  have hz : (0,0) ∉ insert (3^(m+1)-1,3^(m+1)-1) (diagonal m) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · have hx := congrArg Prod.fst h
      dsimp at hx
      rw [pow_succ] at hx
      omega
    · have hh := (diagonal_mem _ _ _).mp h
      omega
  unfold cover
  rw [Finset.card_insert_of_notMem hz,Finset.card_insert_of_notMem hf,diagonal_card]

theorem cover_subset (m : Nat) : cover m ⊆ cells (m+1) := by
  rintro ⟨x,y⟩ h
  rcases Finset.mem_insert.mp h with he | h
  · rw [he]; exact (mem_cells _ _ _).mpr (valid_zero _)
  rcases Finset.mem_insert.mp h with he | h
  · rw [he]; exact (mem_cells _ _ _).mpr (valid_far _)
  · have hh := (diagonal_mem _ _ _).mp h
    apply (mem_cells _ _ _).mpr
    exact ⟨hh.1,by omega⟩

theorem cover_member_cases (m : Nat) (x y : Int) (h : (x,y) ∈ cover m) :
    (x=0 ∧ y=0) ∨ (x=3^(m+1)-1 ∧ y=3^(m+1)-1) ∨
      ((x%3=0 ∧ y%3=2) ∨ (x%3=2 ∧ y%3=0)) := by
  rcases Finset.mem_insert.mp h with he | h
  · left; simpa only [Prod.mk.injEq] using he
  rcases Finset.mem_insert.mp h with he | h
  · right; left; simpa only [Prod.mk.injEq] using he
  · right; right; exact ((diagonal_mem _ _ _).mp h).2

theorem cover_independent (m : Nat) : independent (cover m) := by
  rintro ⟨x,y⟩ hp ⟨u,v⟩ hq ha
  have hbp := valid_bounds _ _ _ ((mem_cells _ _ _).mp (cover_subset m hp))
  have hbq := valid_bounds _ _ _ ((mem_cells _ _ _).mp (cover_subset m hq))
  rw [pow_succ] at hbp hbq
  have hp := cover_member_cases _ _ _ hp
  have hq := cover_member_cases _ _ _ hq
  have hpos : 0 < (3:Int)^m := three_pos m
  simp only [adjacent] at ha
  rw [pow_succ] at hp hq
  omega

theorem diagonal_in_cover (m : Nat) (x y : Int)
    (h : valid m (x/3) (y/3))
    (hr : (x%3=0 ∧ y%3=2) ∨ (x%3=2 ∧ y%3=0)) :
    (x,y) ∈ cover m :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((diagonal_mem _ _ _).mpr ⟨h,hr⟩))

theorem cover_dominates (m : Nat) : dominates (m+1) (cover m) := by
  rintro ⟨x,y⟩ hp
  have h := (mem_cells _ _ _).mp hp
  change valid m (x/3) (y/3) ∧ ¬(x%3=1 ∧ y%3=1) at h
  have cases : (x%3=0 ∧ y%3=0) ∨ (x%3=2 ∧ y%3=2) ∨
    (x%3=0 ∧ y%3=2 ∨ x%3=2 ∧ y%3=0) ∨
    (x%3=0 ∧ y%3=1) ∨ (x%3=1 ∧ y%3=2) ∨
    (x%3=2 ∧ y%3=1) ∨ (x%3=1 ∧ y%3=0) := by omega
  rcases cases with h00|h22|hd|h01|h12|h21|h10
  · by_cases he : x/3=0 ∧ y/3=0
    · exact ⟨(0,0),Finset.mem_insert_self _ _,Or.inl (by congr 1 <;> omega)⟩
    · have hn : x/3≠0 ∨ y/3≠0 := by omega
      rcases valid_predecessor _ _ _ h.1 hn with hl | hr
      · refine ⟨(x-1,y),diagonal_in_cover _ _ _ ?_ (by omega),Or.inr ?_⟩
        · have hx : (x-1)/3=x/3-1 := by omega
          rw [hx]; exact hl
        · simp [adjacent]
      · refine ⟨(x,y-1),diagonal_in_cover _ _ _ ?_ (by omega),Or.inr ?_⟩
        · have hy : (y-1)/3=y/3-1 := by omega
          rw [hy]; exact hr
        · simp [adjacent]
  · by_cases he : x/3=3^m-1 ∧ y/3=3^m-1
    · refine ⟨(3^(m+1)-1,3^(m+1)-1),Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),Or.inl ?_⟩
      rw [pow_succ]
      congr 1 <;> omega
    · have hn : x/3≠3^m-1 ∨ y/3≠3^m-1 := by omega
      rcases valid_successor _ _ _ h.1 hn with hl | hr
      · refine ⟨(x+1,y),diagonal_in_cover _ _ _ ?_ (by omega),Or.inr ?_⟩
        · have hx : (x+1)/3=x/3+1 := by omega
          rw [hx]; exact hl
        · simp [adjacent]
      · refine ⟨(x,y+1),diagonal_in_cover _ _ _ ?_ (by omega),Or.inr ?_⟩
        · have hy : (y+1)/3=y/3+1 := by omega
          rw [hy]; exact hr
        · simp [adjacent]
  · exact ⟨(x,y),diagonal_in_cover _ _ _ h.1 hd,Or.inl rfl⟩
  · refine ⟨(x,y+1),diagonal_in_cover _ _ _ ?_ (by omega),Or.inr ?_⟩
    · have hy : (y+1)/3=y/3 := by omega
      rw [hy]; exact h.1
    · simp [adjacent]
  · refine ⟨(x-1,y),diagonal_in_cover _ _ _ ?_ (by omega),Or.inr ?_⟩
    · have hx : (x-1)/3=x/3 := by omega
      rw [hx]; exact h.1
    · simp [adjacent]
  · refine ⟨(x,y-1),diagonal_in_cover _ _ _ ?_ (by omega),Or.inr ?_⟩
    · have hy : (y-1)/3=y/3 := by omega
      rw [hy]; exact h.1
    · simp [adjacent]
  · refine ⟨(x+1,y),diagonal_in_cover _ _ _ ?_ (by omega),Or.inr ?_⟩
    · have hx : (x+1)/3=x/3 := by omega
      rw [hx]; exact h.1
    · simp [adjacent]

theorem upper_all (m : Nat) :
    ∃ D : Finset Cell, D ⊆ cells (m+1) ∧ dominates (m+1) D ∧ independent D ∧ D.card=2*8^m+2 :=
  ⟨cover m,cover_subset m,cover_dominates m,cover_independent m,cover_card m⟩

/-- Every cell on the complete top row exists. -/
theorem valid_axis (n : Nat) (x : Int) (hx : 0≤x) (hlim : x<3^n) : valid n x 0 := by
  induction n generalizing x with
  | zero => simp [valid]; omega
  | succ n ih =>
    change valid n (x/3) (0/3) ∧ ¬(x%3=1 ∧ (0:Int)%3=1)
    rw [pow_succ] at hlim
    exact ⟨ih _ (by omega) (by omega),by omega⟩

def hit (p q : Cell) : Prop := p=q ∨ adjacent p q

def uniqueHit (D : Finset Cell) (p : Cell) : Prop :=
  ∀ q ∈ D, ∀ r ∈ D, hit p q → hit p r → q=r

/-- Closed neighborhoods on the top row: the upward point cannot belong to D. -/
theorem top_hit_cases (m : Nat) (D : Finset Cell) (hsub : D ⊆ cells (m+1))
    (hdom : dominates (m+1) D) (x : Int) (hx : 0≤x) (hlim : x<3^(m+1)) :
    (x,0)∈D ∨ (x-1,0)∈D ∨ (x+1,0)∈D ∨ (x,1)∈D := by
  have hm := (mem_cells _ _ _).mpr (valid_axis _ _ hx hlim)
  obtain ⟨⟨u,v⟩,hd,hh⟩ := hdom (x,0) hm
  have hb := valid_bounds _ _ _ ((mem_cells _ _ _).mp (hsub hd))
  simp only [adjacent,Prod.mk.injEq] at hh
  have hc : (u=x ∧ v=0) ∨ (u=x-1 ∧ v=0) ∨ (u=x+1 ∧ v=0) ∨ (u=x ∧ v=1) := by omega
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl hd
  · exact Or.inr (Or.inl hd)
  · exact Or.inr (Or.inr (Or.inl hd))
  · exact Or.inr (Or.inr (Or.inr hd))

def lc (i : Nat) : Cell := (3*(i:Int),0)
def rc (i : Nat) : Cell := (3*(i:Int)+2,0)
def tc (i : Nat) : Cell := (3*(i:Int)+1,0)

/-- The no-defect hypothesis on one whole outer side is contradictory.
    The condition on uniqueness encodes the absence of surplus coverage. -/
theorem top_boundary_obstruction (m L : Nat) (D : Finset Cell)
    (hsize : 3*(L:Int)=3^(m+1)) (hL : 0<L)
    (hsub : D ⊆ cells (m+1)) (hdom : dominates (m+1) D)
    (noTop : ∀ i<L, tc i ∉ D)
    (noEndL : (0,1)∉D) (noEndR : (3*(L:Int)-1,1)∉D)
    (uniqueTop : ∀ i<L, uniqueHit D (tc i))
    (uniqueInterface : ∀ i, i+1<L → uniqueHit D (3*(i:Int)+2,1)) : False := by
  have bound : ∀ p∈D, 0≤p.1 ∧ p.1<3*(L:Int) := by
    rintro ⟨x,y⟩ hp
    have hb := valid_bounds _ _ _ ((mem_cells _ _ _).mp (hsub hp))
    dsimp
    omega
  have row : ∀ x : Int, 0≤x → x<3*(L:Int) →
      (x,0)∈D ∨ (x-1,0)∈D ∨ (x+1,0)∈D ∨ (x,1)∈D := by
    intro x hx hlim
    exact top_hit_cases m D hsub hdom x hx (by omega)
  have each : ∀ i<L, lc i∈D ∨ rc i∈D := by
    intro i hi
    have hh := row (3*(i:Int)+1) (by omega) (by omega)
    rcases hh with a|b|c|d
    · exact False.elim (noTop i hi a)
    · left
      have eq : (3*(i:Int)+1-1, (0:Int))=lc i := by simp [lc]
      rw [eq] at b
      exact b
    · exact Or.inr c
    · have hv := (mem_cells _ _ _).mp (hsub d)
      change valid m ((3*(i:Int)+1)/3) (1/3) ∧ ¬((3*(i:Int)+1)%3=1 ∧ (1:Int)%3=1) at hv
      exact False.elim (hv.2 ⟨by omega,by decide⟩)
  have excl : ∀ i<L, lc i∈D → rc i∉D := by
    intro i hi hl hr
    have he := uniqueTop i hi (lc i) hl (rc i) hr
      (by simp [hit,adjacent,lc,tc])
      (by simp [hit,adjacent,rc,tc]; omega)
    have hx := congrArg Prod.fst he
    simp [lc,rc] at hx
  have start : lc 0∈D := by
    have hh := row 0 (by omega) (by omega)
    rcases hh with a|b|c|d
    · exact a
    · have hb := bound _ b
      dsimp at hb
      omega
    · exact False.elim (noTop 0 hL (by simpa [tc] using c))
    · exact False.elim (noEndL d)
  have step : ∀ i, i+1<L → lc i∈D → lc (i+1)∈D := by
    intro i hi hl
    by_contra hn
    have hr := excl i (by omega) hl
    have ta := noTop i (by omega)
    have tb := noTop (i+1) hi
    have rowa := row (3*(i:Int)+2) (by omega) (by omega)
    have rowb := row (3*((i+1:Nat):Int)) (by omega) (by omega)
    have eq1 : (3*(i:Int)+2-1,(0:Int))=tc i := by simp [tc]; omega
    have eq2 : (3*(i:Int)+2+1,(0:Int))=lc (i+1) := by simp [lc]; omega
    have eq3 : (3*((i+1:Nat):Int)-1,(0:Int))=rc i := by simp [rc]; omega
    have eq4 : (3*((i+1:Nat):Int)+1,(0:Int))=tc (i+1) := rfl
    rw [eq1,eq2] at rowa
    rw [eq3,eq4] at rowb
    have pa : (3*(i:Int)+2,1)∈D := by
      exact rowa.resolve_left hr |>.resolve_left ta |>.resolve_left hn
    have pb : (3*((i+1:Nat):Int),1)∈D := by
      exact rowb.resolve_left hn |>.resolve_left hr |>.resolve_left tb
    have he := uniqueInterface i hi _ pa _ pb (Or.inl rfl)
      (by simp [hit,adjacent]; omega)
    have hx := congrArg Prod.fst he
    dsimp at hx
    omega
  have allLeft : ∀ i<L, lc i∈D := by
    intro i
    induction i with
    | zero => intro _; exact start
    | succ i ih =>
      intro hi
      exact step i hi (ih (by omega))
  have lastEq : (3*(L:Int)-1,(0:Int))=rc (L-1) := by
    simp [rc]; omega
  have lastMid : (3*(L:Int)-1-1,(0:Int))=tc (L-1) := by
    simp [tc]; omega
  have last : rc (L-1)∈D := by
    have hh := row (3*(L:Int)-1) (by omega) (by omega)
    rcases hh with a|b|c|d
    · rwa [lastEq] at a
    · rw [lastMid] at b
      exact False.elim (noTop (L-1) (by omega) b)
    · have hb := bound _ c
      dsimp at hb
      omega
    · exact False.elim (noEndR d)
  exact excl (L-1) (by omega) (allLeft _ (by omega)) last

/-- Side midpoints (ports) in every elementary block. -/
def portOffsets : Finset Cell := {(1,0),(2,1),(1,2),(0,1)}

def ports (m : Nat) : Finset Cell :=
  ((cells m) ×ˢ portOffsets).image refineCell

theorem ports_card (m : Nat) : (ports m).card=4*8^m := by
  unfold ports
  rw [Finset.card_image_of_injOn (refine_inj _ _ (by
    rintro ⟨a,b⟩ hp
    simp [portOffsets,Prod.mk.injEq] at hp
    omega)),Finset.card_product,cells_card]
  have hc : portOffsets.card=4 := by decide
  rw [hc]
  omega

def portResid (x y : Int) : Prop :=
  (x%3=1 ∧ y%3≠1) ∨ (x%3≠1 ∧ y%3=1)

theorem ports_mem (m : Nat) (x y : Int) :
    (x,y)∈ports m ↔ valid m (x/3) (y/3) ∧ portResid x y := by
  unfold ports
  constructor
  · intro h
    obtain ⟨⟨⟨a,b⟩,⟨u,v⟩⟩,hp,he⟩ := Finset.mem_image.mp h
    obtain ⟨hc,ho⟩ := Finset.mem_product.mp hp
    have hv := (mem_cells _ _ _).mp hc
    simp [portOffsets,Prod.mk.injEq] at ho
    change (3*a+u,3*b+v)=(x,y) at he
    have ex := congrArg Prod.fst he
    have ey := congrArg Prod.snd he
    dsimp at ex ey
    have hx : x/3=a := by omega
    have hy : y/3=b := by omega
    rw [hx,hy]
    exact ⟨hv,by unfold portResid; omega⟩
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨((x/3,y/3),(x%3,y%3)),Finset.mem_product.mpr ⟨(mem_cells _ _ _).mpr h.1,?_⟩,?_⟩
    · have hr := h.2
      unfold portResid at hr
      simp [portOffsets,Prod.mk.injEq]
      omega
    · change (3*(x/3)+x%3,3*(y/3)+y%3)=(x,y)
      congr 1 <;> omega

theorem ports_subset (m : Nat) : ports m ⊆ cells (m+1) := by
  rintro ⟨x,y⟩ hp
  have h := (ports_mem _ _ _).mp hp
  apply (mem_cells _ _ _).mpr
  exact ⟨h.1,by have hr:=h.2; unfold portResid at hr; omega⟩

/-- Every closed neighborhood hits at most two ports, by explicit residue classes. -/
theorem port_pair (m : Nat) (x y : Int) (h : (x,y) ∈ cells (m+1)) :
    ∃ a b : Cell, ∀ p∈ports m, hit p (x,y) → p=a ∨ p=b := by
  have hv := (mem_cells _ _ _).mp h
  change valid m (x/3) (y/3) ∧ ¬(x%3=1 ∧ y%3=1) at hv
  have cases : (x%3=0 ∧ y%3=0) ∨ (x%3=2 ∧ y%3=0) ∨
    (x%3=0 ∧ y%3=2) ∨ (x%3=2 ∧ y%3=2) ∨
    (x%3=1 ∧ y%3=0) ∨ (x%3=2 ∧ y%3=1) ∨
    (x%3=1 ∧ y%3=2) ∨ (x%3=0 ∧ y%3=1) := by omega
  rcases cases with hc|hc|hc|hc|hc|hc|hc|hc
  · refine ⟨(x+1,y),(x,y+1),?_⟩
    rintro ⟨u,v⟩ hp hh
    have hr := ((ports_mem _ _ _).mp hp).2
    unfold portResid at hr
    simp [hit,adjacent,Prod.mk.injEq] at hh ⊢
    omega
  · refine ⟨(x-1,y),(x,y+1),?_⟩
    rintro ⟨u,v⟩ hp hh
    have hr := ((ports_mem _ _ _).mp hp).2
    unfold portResid at hr
    simp [hit,adjacent,Prod.mk.injEq] at hh ⊢
    omega
  · refine ⟨(x+1,y),(x,y-1),?_⟩
    rintro ⟨u,v⟩ hp hh
    have hr := ((ports_mem _ _ _).mp hp).2
    unfold portResid at hr
    simp [hit,adjacent,Prod.mk.injEq] at hh ⊢
    omega
  · refine ⟨(x-1,y),(x,y-1),?_⟩
    rintro ⟨u,v⟩ hp hh
    have hr := ((ports_mem _ _ _).mp hp).2
    unfold portResid at hr
    simp [hit,adjacent,Prod.mk.injEq] at hh ⊢
    omega
  · refine ⟨(x,y),(x,y-1),?_⟩
    rintro ⟨u,v⟩ hp hh
    have hr := ((ports_mem _ _ _).mp hp).2
    unfold portResid at hr
    simp [hit,adjacent,Prod.mk.injEq] at hh ⊢
    omega
  · refine ⟨(x,y),(x+1,y),?_⟩
    rintro ⟨u,v⟩ hp hh
    have hr := ((ports_mem _ _ _).mp hp).2
    unfold portResid at hr
    simp [hit,adjacent,Prod.mk.injEq] at hh ⊢
    omega
  · refine ⟨(x,y),(x,y+1),?_⟩
    rintro ⟨u,v⟩ hp hh
    have hr := ((ports_mem _ _ _).mp hp).2
    unfold portResid at hr
    simp [hit,adjacent,Prod.mk.injEq] at hh ⊢
    omega
  · refine ⟨(x,y),(x-1,y),?_⟩
    rintro ⟨u,v⟩ hp hh
    have hr := ((ports_mem _ _ _).mp hp).2
    unfold portResid at hr
    simp [hit,adjacent,Prod.mk.injEq] at hh ⊢
    omega

noncomputable def portNeighbors (m : Nat) (q : Cell) : Finset Cell := by
  classical
  exact (ports m).filter (fun p => hit p q)

theorem portNeighbors_mem (m : Nat) (p q : Cell) :
    p∈portNeighbors m q ↔ p∈ports m ∧ hit p q := by
  classical
  simp [portNeighbors]

theorem port_degree_le_two (m : Nat) (q : Cell) (hq : q∈cells (m+1)) :
    (portNeighbors m q).card≤2 := by
  classical
  obtain ⟨x,y⟩:=q
  obtain ⟨a,b,h⟩ := port_pair m x y hq
  have hs : portNeighbors m (x,y) ⊆ {a,b} := by
    intro p hp
    have hh := (portNeighbors_mem _ _ _).mp hp
    simpa using h p hh.1 hh.2
  calc
    _ ≤ ({a,b}:Finset Cell).card := Finset.card_le_card hs
    _ ≤ 2 := by
      by_cases he : a=b
      · simp [he]
      · have hn : a ∉ ({b}:Finset Cell) := by simpa using he
        rw [Finset.card_insert_of_notMem hn]
        simp

/-- A selected port on the top outer boundary hits exactly one port. -/
theorem top_port_degree (m : Nat) (i : Nat) (h : tc i∈cells (m+1)) :
    (portNeighbors m (tc i)).card=1 := by
  classical
  have hh := (mem_cells _ _ _).mp h
  change valid m ((3*(i:Int)+1)/3) (0/3) ∧ _ at hh
  have hp : tc i∈ports m := by
    change (3*(i:Int)+1,0)∈ports m
    exact (ports_mem _ _ _).mpr ⟨hh.1,by unfold portResid; omega⟩
  have he : portNeighbors m (tc i)={tc i} := by
    ext p
    constructor
    · intro hmem
      rcases p with ⟨u,v⟩
      have hm := (portNeighbors_mem _ _ _).mp hmem
      have hr := ((ports_mem _ _ _).mp hm.1).2
      have hb := valid_bounds _ _ _ ((mem_cells _ _ _).mp (ports_subset _ hm.1))
      have ht := hm.2
      unfold portResid at hr
      simp [hit,adjacent,tc,Prod.mk.injEq] at ht
      simp [tc,Prod.mk.injEq]
      omega
    · intro hmem
      have eq := Finset.mem_singleton.mp hmem
      rw [eq]
      exact (portNeighbors_mem _ _ _).mpr ⟨hp,Or.inl rfl⟩
  rw [he]
  simp

open scoped BigOperators

noncomputable def hitNeighbors (D : Finset Cell) (p : Cell) : Finset Cell := by
  classical
  exact D.filter (fun q => hit p q)

theorem hitNeighbors_mem (D : Finset Cell) (p q : Cell) :
    q∈hitNeighbors D p ↔ q∈D ∧ hit p q := by
  classical
  simp [hitNeighbors]

theorem card_filter_indicator {α : Type} [DecidableEq α] (s : Finset α)
    (P : α → Prop) [DecidablePred P] :
    (s.filter P).card = ∑ a ∈ s, if P a then (1:Nat) else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    by_cases h : P a
    · have hn : a ∉ s.filter P := by simp [ha]
      rw [Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem hn,
        Finset.sum_insert ha, if_pos h, ih]
      omega
    · rw [Finset.filter_insert, if_neg h, Finset.sum_insert ha, if_neg h, ih]
      simp

theorem incidence_sum (m : Nat) (D : Finset Cell) :
    (∑ p ∈ ports m, (hitNeighbors D p).card) =
    (∑ q ∈ D, (portNeighbors m q).card) := by
  classical
  simp only [hitNeighbors,portNeighbors,card_filter_indicator]
  exact Finset.sum_comm

theorem hit_count_pos (m : Nat) (D : Finset Cell) (hdom : dominates (m+1) D)
    (p : Cell) (hp : p∈ports m) : 1≤(hitNeighbors D p).card := by
  obtain ⟨q,hq,hh⟩ := hdom p (ports_subset m hp)
  have hn : q∈hitNeighbors D p := (hitNeighbors_mem _ _ _).mpr ⟨hq,hh⟩
  have hpos := Finset.card_pos.mpr ⟨q,hn⟩
  omega

noncomputable def defectMass (m : Nat) (D : Finset Cell) : Nat :=
  ∑ q ∈ D, (2-(portNeighbors m q).card)

noncomputable def surplusMass (m : Nat) (D : Finset Cell) : Nat :=
  ∑ p ∈ ports m, ((hitNeighbors D p).card-1)

/-- Exact incidence budget, for arbitrary dominating sets, not merely independent sets. -/
theorem exact_budget (m : Nat) (D : Finset Cell) (hsub : D ⊆ cells (m+1))
    (hdom : dominates (m+1) D) :
    2*D.card = 4*8^m+defectMass m D+surplusMass m D := by
  have upper : (∑ q ∈ D, (portNeighbors m q).card)+defectMass m D=2*D.card := by
    unfold defectMass
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ q ∈ D, (2:Nat) := by
        apply Finset.sum_congr rfl
        intro q hq
        have hd := port_degree_le_two m q (hsub hq)
        omega
      _ = _ := by simp [Nat.mul_comm]
  have lower : (ports m).card+surplusMass m D=(∑ p ∈ ports m, (hitNeighbors D p).card) := by
    unfold surplusMass
    calc
      _ = (∑ p ∈ ports m, (1:Nat)) + (∑ p ∈ ports m, ((hitNeighbors D p).card-1)) := by simp
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p hp
        have hh := hit_count_pos m D hdom p hp
        omega
  rw [incidence_sum,ports_card] at lower
  omega

theorem base_lower (m : Nat) (D : Finset Cell) (hsub : D ⊆ cells (m+1))
    (hdom : dominates (m+1) D) : 2*8^m≤D.card := by
  have h := exact_budget m D hsub hdom
  omega

/-- Every outer port, including a perpendicular endpoint port, costs one defect unit. -/
theorem outer_port_degree (m : Nat) (x y : Int) (h : (x,y)∈cells (m+1))
    (houter : (x=0 ∧ y%3=1) ∨ (x=3^(m+1)-1 ∧ y%3=1) ∨
      (y=0 ∧ x%3=1) ∨ (y=3^(m+1)-1 ∧ x%3=1)) :
    (portNeighbors m (x,y)).card=1 := by
  classical
  have hv := (mem_cells _ _ _).mp h
  change valid m (x/3) (y/3) ∧ _ at hv
  have hp : (x,y)∈ports m := by
    apply (ports_mem _ _ _).mpr
    refine ⟨hv.1,?_⟩
    unfold portResid
    rw [pow_succ] at houter
    omega
  have he : portNeighbors m (x,y)={(x,y)} := by
    ext p
    constructor
    · intro hm
      rcases p with ⟨u,v⟩
      have hh := (portNeighbors_mem _ _ _).mp hm
      have hr := ((ports_mem _ _ _).mp hh.1).2
      have hb := valid_bounds _ _ _ ((mem_cells _ _ _).mp (ports_subset _ hh.1))
      have ht := hh.2
      unfold portResid at hr
      simp [hit,adjacent,Prod.mk.injEq] at ht
      simp [Prod.mk.injEq]
      rw [pow_succ] at hb houter
      omega
    · intro hm
      rw [Finset.mem_singleton.mp hm]
      exact (portNeighbors_mem _ _ _).mpr ⟨hp,Or.inl rfl⟩
  rw [he]
  simp

theorem top_ports (m L : Nat) (hsize : 3*(L:Int)=3^(m+1)) (i : Nat) (hi : i<L) :
    tc i∈ports m := by
  change (3*(i:Int)+1,0)∈ports m
  have hsize' : (L:Int)=3^m := by rw [pow_succ] at hsize; omega
  apply (ports_mem _ _ _).mpr
  have ha := valid_axis m (i:Int) (by omega) (by omega)
  refine ⟨?_,?_⟩
  · have eq : (3*(i:Int)+1)/3=(i:Int) := by omega
    rw [eq]
    exact ha
  · unfold portResid
    omega

theorem interface_ports (m L : Nat) (hsize : 3*(L:Int)=3^(m+1)) (i : Nat) (hi : i<L) :
    (3*(i:Int)+2,1)∈ports m := by
  have hsize' : (L:Int)=3^m := by rw [pow_succ] at hsize; omega
  apply (ports_mem _ _ _).mpr
  have ha := valid_axis m (i:Int) (by omega) (by omega)
  refine ⟨?_,?_⟩
  · have eq : (3*(i:Int)+2)/3=(i:Int) := by omega
    rw [eq]
    exact ha
  · unfold portResid
    omega

theorem unique_of_small (D : Finset Cell) (p : Cell)
    (hs : (hitNeighbors D p).card≤1) : uniqueHit D p := by
  classical
  intro q hq r hr hhitq hhitr
  by_contra hn
  have sub : ({q,r}:Finset Cell) ⊆ hitNeighbors D p := by
    intro z hz
    rcases Finset.mem_insert.mp hz with he | he
    · rw [he]
      exact (hitNeighbors_mem _ _ _).mpr ⟨hq,hhitq⟩
    · rw [Finset.mem_singleton.mp he]
      exact (hitNeighbors_mem _ _ _).mpr ⟨hr,hhitr⟩
  have hc : ({q,r}:Finset Cell).card=2 := by
    have hq' : q∉({r}:Finset Cell) := by simpa using hn
    rw [Finset.card_insert_of_notMem hq']
    simp
  have hh := Finset.card_le_card sub
  omega

theorem defect_single (m : Nat) (D : Finset Cell) (q : Cell) (hq : q∈D) :
    2-(portNeighbors m q).card≤defectMass m D := by
  unfold defectMass
  exact Finset.single_le_sum (f := fun q => 2-(portNeighbors m q).card) (fun b _ => Nat.zero_le _) hq

theorem surplus_single (m : Nat) (D : Finset Cell) (p : Cell) (hp : p∈ports m) :
    (hitNeighbors D p).card-1≤surplusMass m D := by
  unfold surplusMass
  exact Finset.single_le_sum (f := fun p => (hitNeighbors D p).card-1) (fun b _ => Nat.zero_le _) hp

/-- Already excludes zero budget: even one complete side forces at least one
    unit, and the exact incidence identity makes the total budget even. -/
theorem no_zero_budget (m L : Nat) (D : Finset Cell)
    (hsize : 3*(L:Int)=3^(m+1)) (hL : 0<L)
    (hsub : D ⊆ cells (m+1)) (hdom : dominates (m+1) D)
    (hA : defectMass m D=0) (hE : surplusMass m D=0) : False := by
  have noOuter : ∀ x y : Int, (x=0 ∧ y%3=1) ∨ (x=3^(m+1)-1 ∧ y%3=1) ∨
      (y=0 ∧ x%3=1) ∨ (y=3^(m+1)-1 ∧ x%3=1) → (x,y)∉D := by
    intro x y ho hd
    have hdeg := outer_port_degree m x y (hsub hd) ho
    have hmass := defect_single m D (x,y) hd
    omega
  have unique : ∀ p∈ports m, uniqueHit D p := by
    intro p hp
    have hm := surplus_single m D p hp
    apply unique_of_small
    omega
  apply top_boundary_obstruction m L D hsize hL hsub hdom
  · intro i _
    change (3*(i:Int)+1,0)∉D
    exact noOuter _ _ (by omega)
  · exact noOuter 0 1 (by omega)
  · exact noOuter (3*(L:Int)-1) 1 (by omega)
  · intro i hi
    exact unique _ (top_ports m L hsize i hi)
  · intro i hi
    exact unique _ (interface_ports m L hsize i (by omega))

theorem base_plus_one (m : Nat) (D : Finset Cell)
    (hsub : D⊆cells (m+1)) (hdom : dominates (m+1) D) :
    2*8^m+1≤D.card := by
  have hb := exact_budget m D hsub hdom
  by_contra hn
  have hA : defectMass m D=0 := by omega
  have hE : surplusMass m D=0 := by omega
  have hs : 3*((3^m:Nat):Int)=3^(m+1) := by
    simp [pow_succ,Int.mul_comm]
  have hL : 0<(3:Nat)^m := Nat.pow_pos (by decide)
  exact no_zero_budget m (3^m) D hs hL hsub hdom hA hE

/-- Adding leading zero ternary digits leaves a valid cell valid. -/
theorem valid_extend (n : Nat) (x y : Int) (h : valid n x y) : valid (n+1) x y := by
  induction n generalizing x y with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    simp [valid]
  | succ n ih =>
    exact ⟨ih _ _ h.1,h.2⟩

theorem valid_mono (n m : Nat) (x y : Int) (hnm : n≤m) (h : valid n x y) :
    valid m x y := by
  induction m with
  | zero =>
    have eq : n=0 := by omega
    simpa [eq] using h
  | succ m ih =>
    by_cases he : n=m+1
    · simpa [he] using h
    · exact valid_extend _ _ _ (ih (by omega))

theorem closed_hit_cases (m : Nat) (D : Finset Cell) (hdom : dominates (m+1) D)
    (x y : Int) (hp : (x,y)∈cells (m+1)) :
    (x,y)∈D ∨ (x-1,y)∈D ∨ (x+1,y)∈D ∨ (x,y-1)∈D ∨ (x,y+1)∈D := by
  obtain ⟨⟨u,v⟩,hd,hh⟩ := hdom (x,y) hp
  simp only [adjacent,Prod.mk.injEq] at hh
  have hc : (u=x ∧ v=y) ∨ (u=x-1 ∧ v=y) ∨ (u=x+1 ∧ v=y) ∨
      (u=x ∧ v=y-1) ∨ (u=x ∧ v=y+1) := by omega
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl hd
  · exact Or.inr (Or.inl hd)
  · exact Or.inr (Or.inr (Or.inl hd))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hd)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hd)))

/-- Exact two-block obstruction in the original coordinates, not an
    arithmetic relaxation. The only missing premises are global-budget consequences. -/
theorem local_corner_impossible (m : Nat) (hm : 1≤m) (D : Finset Cell)
    (hsub : D⊆cells (m+1)) (hdom : dominates (m+1) D)
    (hu : ∀ p∈ports m, uniqueHit D p)
    (west : (0,1)∈D) (north : (1,0)∉D)
    (westNext : (0,4)∉D) (eastNext : (2,4)∉D) : False := by
  have portSmall : ∀ x y : Int, valid 1 (x/3) (y/3) → portResid x y → (x,y)∈ports m := by
    intro x y hv hr
    exact (ports_mem _ _ _).mpr ⟨valid_mono 1 m _ _ hm hv,hr⟩
  have pW : ((0,1):Cell)∈ports m := portSmall 0 1 (by simp [valid]) (by simp [portResid])
  have pN : ((1,0):Cell)∈ports m := portSmall 1 0 (by simp [valid]) (by simp [portResid])
  have pE : ((2,1):Cell)∈ports m := portSmall 2 1 (by simp [valid]) (by simp [portResid])
  have pS : ((1,2):Cell)∈ports m := portSmall 1 2 (by simp [valid]) (by simp [portResid])
  have pnN : ((1,3):Cell)∈ports m := portSmall 1 3 (by simp [valid]) (by simp [portResid])
  have pnW : ((0,4):Cell)∈ports m := portSmall 0 4 (by simp [valid]) (by simp [portResid])
  have pnE : ((2,4):Cell)∈ports m := portSmall 2 4 (by simp [valid]) (by simp [portResid])
  have pnS : ((1,5):Cell)∈ports m := portSmall 1 5 (by simp [valid]) (by simp [portResid])
  have conflict : ∀ p∈ports m, ∀ q∈D, ∀ r∈D, hit p q → hit p r → q≠r → False := by
    intro p hp q hq r hr h1 h2 hne
    exact hne (hu p hp q hq r hr h1 h2)
  have na : (0,0)∉D := by
    intro hh
    exact conflict _ pW _ west _ hh (by simp [hit,adjacent]) (by simp [hit,adjacent]) (by decide)
  have nb : (0,2)∉D := by
    intro hh
    exact conflict _ pW _ west _ hh (by simp [hit,adjacent]) (by simp [hit,adjacent]) (by decide)
  have hole : ∀ x y : Int, x%3=1 → y%3=1 → (x,y)∉D := by
    intro x y hx hy hd
    have hv := (mem_cells _ _ _).mp (hsub hd)
    exact hv.2 ⟨hx,hy⟩
  have outside : ∀ x y : Int, x<0 ∨ y<0 → (x,y)∉D := by
    intro x y hneg hd
    have hb := valid_bounds _ _ _ ((mem_cells _ _ _).mp (hsub hd))
    omega
  have hhole : (3,4)∉D := by
    intro hd
    have hv := (mem_cells _ _ _).mp (hsub hd)
    have hv' : valid m 1 1 := hv.1
    cases m with
    | zero => omega
    | succ m => exact hv'.2 ⟨by decide,by decide⟩
  have hc : (2,0)∈D := by
    have hh := closed_hit_cases m D hdom 1 0 (ports_subset _ pN)
    change (1,0)∈D ∨ (0,0)∈D ∨ (2,0)∈D ∨ (1,-1)∈D ∨ (1,1)∈D at hh
    rcases hh with h|h|h|h|h
    · exact False.elim (north h)
    · exact False.elim (na h)
    · exact h
    · exact False.elim (outside 1 (-1) (by omega) h)
    · exact False.elim (hole 1 1 (by decide) (by decide) h)
  have nd : (2,2)∉D := by
    intro hh
    exact conflict _ pE _ hc _ hh (by simp [hit,adjacent]) (by simp [hit,adjacent]) (by decide)
  have cross : (1,2)∈D ∨ (1,3)∈D := by
    have hh := closed_hit_cases m D hdom 1 2 (ports_subset _ pS)
    change (1,2)∈D ∨ (0,2)∈D ∨ (2,2)∈D ∨ (1,1)∈D ∨ (1,3)∈D at hh
    rcases hh with h|h|h|h|h
    · exact Or.inl h
    · exact False.elim (nb h)
    · exact False.elim (nd h)
    · exact False.elim (hole 1 1 (by decide) (by decide) h)
    · exact Or.inr h
  have nc1 : (0,3)∉D := by
    intro hh
    rcases cross with h|h
    · exact conflict _ pnN _ h _ hh (by simp [hit,adjacent]) (by simp [hit,adjacent]) (by decide)
    · exact conflict _ pnN _ h _ hh (by simp [hit,adjacent]) (by simp [hit,adjacent]) (by decide)
  have nc2 : (2,3)∉D := by
    intro hh
    rcases cross with h|h
    · exact conflict _ pnN _ h _ hh (by simp [hit,adjacent]) (by simp [hit,adjacent]) (by decide)
    · exact conflict _ pnN _ h _ hh (by simp [hit,adjacent]) (by simp [hit,adjacent]) (by decide)
  have lastW : (0,5)∈D := by
    have hh := closed_hit_cases m D hdom 0 4 (ports_subset _ pnW)
    change (0,4)∈D ∨ (-1,4)∈D ∨ (1,4)∈D ∨ (0,3)∈D ∨ (0,5)∈D at hh
    rcases hh with h|h|h|h|h
    · exact False.elim (westNext h)
    · exact False.elim (outside (-1) 4 (by omega) h)
    · exact False.elim (hole 1 4 (by decide) (by decide) h)
    · exact False.elim (nc1 h)
    · exact h
  have lastE : (2,5)∈D := by
    have hh := closed_hit_cases m D hdom 2 4 (ports_subset _ pnE)
    change (2,4)∈D ∨ (1,4)∈D ∨ (3,4)∈D ∨ (2,3)∈D ∨ (2,5)∈D at hh
    rcases hh with h|h|h|h|h
    · exact False.elim (eastNext h)
    · exact False.elim (hole 1 4 (by decide) (by decide) h)
    · exact False.elim (hhole h)
    · exact False.elim (nc2 h)
    · exact h
  exact conflict _ pnS _ lastW _ lastE (by simp [hit,adjacent]) (by simp [hit,adjacent]) (by decide)

/-- Geometry-preserving reflections and exchange of coordinates. -/
theorem valid_swap (n : Nat) (x y : Int) : valid n y x ↔ valid n x y := by
  induction n generalizing x y with
  | zero => simp [valid]; omega
  | succ n ih =>
    change (valid n (y/3) (x/3) ∧ ¬(y%3=1 ∧ x%3=1)) ↔
      (valid n (x/3) (y/3) ∧ ¬(x%3=1 ∧ y%3=1))
    rw [ih]
    constructor <;> intro h <;> exact ⟨h.1,by omega⟩

theorem valid_reflect_x (n : Nat) (x y : Int) :
    valid n (3^n-1-x) y ↔ valid n x y := by
  induction n generalizing x y with
  | zero => simp [valid]
  | succ n ih =>
    change (valid n ((3^(n+1)-1-x)/3) (y/3) ∧ ¬((3^(n+1)-1-x)%3=1 ∧ y%3=1)) ↔
      (valid n (x/3) (y/3) ∧ ¬(x%3=1 ∧ y%3=1))
    rw [pow_succ]
    have hq : ((3:Int)^n*3-1-x)/3=3^n-1-x/3 := by omega
    have hr : ((3:Int)^n*3-1-x)%3=2-x%3 := by omega
    rw [hq,hr,ih]
    constructor <;> intro h <;> exact ⟨h.1,by omega⟩

theorem valid_reflect_y (n : Nat) (x y : Int) :
    valid n x (3^n-1-y) ↔ valid n x y := by
  rw [valid_swap n (3^n-1-y) x,valid_reflect_x]
  exact valid_swap n x y

inductive Side where
  | top | bottom | left | right
  deriving DecidableEq

def orient (s : Side) (S : Int) (p : Cell) : Cell :=
  match s with
  | .top => p
  | .bottom => (p.1,S-1-p.2)
  | .left => (p.2,p.1)
  | .right => (S-1-p.2,S-1-p.1)

theorem orient_inv (s : Side) (S : Int) (p : Cell) :
    orient s S (orient s S p)=p := by
  rcases p with ⟨x,y⟩
  cases s <;> simp [orient]

theorem orient_cells (s : Side) (n : Nat) (p : Cell) :
    orient s (3^n) p ∈ cells n ↔ p∈cells n := by
  rcases p with ⟨x,y⟩
  cases s
  · rfl
  · simp only [orient,mem_cells,valid_reflect_y]
  · simp only [orient,mem_cells,valid_swap]
  · simp only [orient,mem_cells,valid_reflect_x,valid_reflect_y,valid_swap]

theorem orient_hit (s : Side) (S : Int) (p q : Cell) :
    hit (orient s S p) (orient s S q) ↔ hit p q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  cases s <;> simp [orient,hit,adjacent,Prod.mk.injEq] <;> omega

theorem ports_iff_cell (m : Nat) (x y : Int) :
    (x,y)∈ports m ↔ (x,y)∈cells (m+1) ∧ portResid x y := by
  rw [ports_mem,mem_cells]
  change (valid m (x/3) (y/3) ∧ portResid x y) ↔
    (valid m (x/3) (y/3) ∧ ¬(x%3=1 ∧ y%3=1)) ∧ portResid x y
  constructor
  · intro h
    refine ⟨⟨h.1,?_⟩,h.2⟩
    have hr := h.2
    unfold portResid at hr
    omega
  · intro h
    exact ⟨h.1.1,h.2⟩

theorem orient_ports (s : Side) (m : Nat) (p : Cell) :
    orient s (3^(m+1)) p∈ports m ↔ p∈ports m := by
  rcases p with ⟨x,y⟩
  have hc := orient_cells s (m+1) (x,y)
  cases s
  · rfl
  · simp only [orient] at hc ⊢
    rw [ports_iff_cell,ports_iff_cell,hc]
    constructor <;> intro h <;> refine ⟨h.1,?_⟩ <;>
      have hr := h.2 <;> unfold portResid at hr ⊢ <;> rw [pow_succ] at * <;> omega
  · simp only [orient] at hc ⊢
    rw [ports_iff_cell,ports_iff_cell,hc]
    constructor <;> intro h <;> refine ⟨h.1,?_⟩ <;>
      have hr := h.2 <;> unfold portResid at hr ⊢ <;> omega
  · simp only [orient] at hc ⊢
    rw [ports_iff_cell,ports_iff_cell,hc]
    constructor <;> intro h <;> refine ⟨h.1,?_⟩ <;>
      have hr := h.2 <;> unfold portResid at hr ⊢ <;> rw [pow_succ] at * <;> omega

def orientSet (s : Side) (S : Int) (D : Finset Cell) : Finset Cell :=
  D.image (orient s S)

theorem orient_set_mem (s : Side) (S : Int) (D : Finset Cell) (p : Cell) :
    p∈orientSet s S D ↔ orient s S p∈D := by
  unfold orientSet
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp h
    rw [←he,orient_inv]
    exact hq
  · intro h
    exact Finset.mem_image.mpr ⟨orient s S p,h,orient_inv _ _ _⟩

theorem orient_set_card (s : Side) (S : Int) (D : Finset Cell) :
    (orientSet s S D).card=D.card := by
  unfold orientSet
  apply Finset.card_image_of_injective
  intro p q h
  have h' := congrArg (orient s S) h
  simpa [orient_inv] using h'

theorem orient_subset (s : Side) (n : Nat) (D : Finset Cell) (h : D⊆cells n) :
    orientSet s (3^n) D ⊆ cells n := by
  intro p hp
  exact (orient_cells s n p).mp (h ((orient_set_mem _ _ _ _).mp hp))

theorem orient_dominates (s : Side) (n : Nat) (D : Finset Cell) (h : dominates n D) :
    dominates n (orientSet s (3^n) D) := by
  intro p hp
  obtain ⟨q,hq,hh⟩ := h _ ((orient_cells s n p).mpr hp)
  refine ⟨orient s (3^n) q,(orient_set_mem _ _ _ _).mpr (by simpa [orient_inv] using hq),?_⟩
  have hh' := (orient_hit s (3^n) (orient s (3^n) p) q).mpr hh
  simpa [orient_inv,hit] using hh'

theorem orient_unique (s : Side) (S : Int) (D : Finset Cell) (p : Cell) :
    uniqueHit D (orient s S p) → uniqueHit (orientSet s S D) p := by
  intro h q hq r hr hq' hr'
  have he := h _ ((orient_set_mem _ _ _ _).mp hq)
    _ ((orient_set_mem _ _ _ _).mp hr)
    ((orient_hit _ _ _ _).mpr hq') ((orient_hit _ _ _ _).mpr hr')
  have hh := congrArg (orient s S) he
  simpa [orient_inv] using hh

def topA (S : Int) (p : Cell) : Prop :=
  (p.2=0 ∧ p.1%3=1) ∨ p=(0,1) ∨ p=(S-1,1)

def topE (S : Int) (p : Cell) : Prop :=
  (p.2=0 ∧ p.1%3=1) ∨ (p.2=1 ∧ 2≤p.1 ∧ p.1≤S-3 ∧ p.1%3≠1)

def sideA (s : Side) (S : Int) (p : Cell) : Prop := topA S (orient s S p)
def sideE (s : Side) (S : Int) (p : Cell) : Prop := topE S (orient s S p)

/-- A genuine selected deficient port or a genuinely multiply covered port
    is present on the top side. -/
theorem top_witness (m L : Nat) (D : Finset Cell)
    (hs : 3*(L:Int)=3^(m+1)) (hL : 0<L)
    (hsub : D⊆cells (m+1)) (hdom : dominates (m+1) D) :
    (∃ p∈D, topA (3*(L:Int)) p) ∨
      ∃ p∈ports m, topE (3*(L:Int)) p ∧ ¬uniqueHit D p := by
  classical
  by_contra hn
  apply top_boundary_obstruction m L D hs hL hsub hdom
  · intro i hi hp
    exact hn (Or.inl ⟨tc i,hp,by simp [topA,tc] <;> omega⟩)
  · intro hp
    exact hn (Or.inl ⟨(0,1),hp,by simp [topA]⟩)
  · intro hp
    exact hn (Or.inl ⟨(3*(L:Int)-1,1),hp,by simp [topA]⟩)
  · intro i hi
    by_contra hu
    exact hn (Or.inr ⟨tc i,top_ports m L hs i hi,by simp [topE,tc] <;> omega,hu⟩)
  · intro i hi
    by_contra hu
    exact hn (Or.inr ⟨(3*(i:Int)+2,1),interface_ports m L hs i (by omega),
      by simp [topE]; omega,hu⟩)

theorem side_witness (s : Side) (m L : Nat) (D : Finset Cell)
    (hs : 3*(L:Int)=3^(m+1)) (hL : 0<L)
    (hsub : D⊆cells (m+1)) (hdom : dominates (m+1) D) :
    (∃ p∈D, sideA s (3^(m+1)) p) ∨
      ∃ p∈ports m, sideE s (3^(m+1)) p ∧ ¬uniqueHit D p := by
  obtain h|h := top_witness m L (orientSet s (3^(m+1)) D) hs hL
    (orient_subset _ _ _ hsub) (orient_dominates _ _ _ hdom)
  · obtain ⟨p,hp,ha⟩:=h
    left
    refine ⟨orient s (3^(m+1)) p,(orient_set_mem _ _ _ _).mp hp,?_⟩
    simpa [sideA,orient_inv,hs] using ha
  · obtain ⟨p,hp,he,hu⟩:=h
    right
    refine ⟨orient s (3^(m+1)) p,(orient_ports _ _ _).mpr hp,?_,?_⟩
    · simpa [sideE,orient_inv,hs] using he
    · intro hh
      exact hu (orient_unique _ _ _ _ hh)

noncomputable def aSide (s : Side) (S : Int) (p : Cell) : Nat := by
  classical
  exact if sideA s S p then 1 else 0

noncomputable def eSide (s : Side) (S : Int) (D : Finset Cell) (p : Cell) : Nat := by
  classical
  exact if sideE s S p then (hitNeighbors D p).card-1 else 0

noncomputable def aScore (S : Int) (p : Cell) : Nat :=
  aSide .top S p+aSide .bottom S p+aSide .left S p+aSide .right S p

noncomputable def eScore (S : Int) (D : Finset Cell) (p : Cell) : Nat :=
  eSide .top S D p+eSide .bottom S D p+eSide .left S D p+eSide .right S D p

/-- Any one deficient vertex can pay for at most two sides. -/
theorem aScore_le_two (S x y : Int) (hS : 9≤S) (hmod : S%3=0) :
    aScore S (x,y)≤2 := by
  classical
  by_cases ht : sideA .top S (x,y) <;>
    by_cases hb : sideA .bottom S (x,y) <;>
    by_cases hl : sideA .left S (x,y) <;>
    by_cases hr : sideA .right S (x,y) <;>
    simp [aScore,aSide,ht,hb,hl,hr] <;>
    simp [sideA,topA,orient,Prod.mk.injEq] at ht hb hl hr <;> omega

/-- The surplus witness strips for distinct sides are disjoint. -/
theorem eScore_le_surplus (S : Int) (D : Finset Cell) (x y : Int)
    (hS : 9≤S) (hmod : S%3=0) :
    eScore S D (x,y)≤(hitNeighbors D (x,y)).card-1 := by
  classical
  by_cases ht : sideE .top S (x,y) <;>
    by_cases hb : sideE .bottom S (x,y) <;>
    by_cases hl : sideE .left S (x,y) <;>
    by_cases hr : sideE .right S (x,y) <;>
    simp [eScore,eSide,ht,hb,hl,hr] <;>
    simp [sideE,topE,orient,Prod.mk.injEq] at ht hb hl hr <;> omega

theorem sideA_outer (s : Side) (m : Nat) (x y : Int)
    (ha : sideA s (3^(m+1)) (x,y)) :
    (x=0 ∧ y%3=1) ∨ (x=3^(m+1)-1 ∧ y%3=1) ∨
      (y=0 ∧ x%3=1) ∨ (y=3^(m+1)-1 ∧ x%3=1) := by
  cases s <;> simp [sideA,topA,orient,Prod.mk.injEq] at ha <;>
    rw [pow_succ] at ha ⊢ <;> omega

theorem sideA_degree (s : Side) (m : Nat) (p : Cell) (hp : p∈cells (m+1))
    (ha : sideA s (3^(m+1)) p) : (portNeighbors m p).card=1 := by
  rcases p with ⟨x,y⟩
  exact outer_port_degree m x y hp (sideA_outer s m x y ha)

theorem size_ge_nine (m : Nat) (hm : 1≤m) : 9≤(3:Int)^(m+1) := by
  cases m with
  | zero => omega
  | succ m =>
    have hp := three_pos m
    rw [pow_succ, pow_succ]
    omega

theorem aScore_le_defect (m : Nat) (hm : 1≤m) (p : Cell)
    (hp : p∈cells (m+1)) :
    aScore (3^(m+1)) p≤2*(2-(portNeighbors m p).card) := by
  classical
  rcases p with ⟨x,y⟩
  have hS := size_ge_nine m hm
  have hmod : (3:Int)^(m+1)%3=0 := by rw [pow_succ]; omega
  have hle := aScore_le_two _ x y hS hmod
  by_cases ht : sideA .top (3^(m+1)) (x,y)
  · rw [sideA_degree _ _ _ hp ht]; omega
  by_cases hb : sideA .bottom (3^(m+1)) (x,y)
  · rw [sideA_degree _ _ _ hp hb]; omega
  by_cases hl : sideA .left (3^(m+1)) (x,y)
  · rw [sideA_degree _ _ _ hp hl]; omega
  by_cases hr : sideA .right (3^(m+1)) (x,y)
  · rw [sideA_degree _ _ _ hp hr]; omega
  simp [aScore,aSide,ht,hb,hl,hr]

theorem side_sum_one (s : Side) (m L : Nat) (D : Finset Cell)
    (hs : 3*(L:Int)=3^(m+1)) (hL : 0<L)
    (hsub : D⊆cells (m+1)) (hdom : dominates (m+1) D) :
    1≤(∑ q ∈ D, aSide s (3^(m+1)) q)+(∑ p ∈ ports m, eSide s (3^(m+1)) D p) := by
  classical
  rcases side_witness s m L D hs hL hsub hdom with h|h
  · obtain ⟨p,hp,ha⟩:=h
    have hh := Finset.single_le_sum (f := aSide s (3^(m+1))) (fun b _ => Nat.zero_le _) hp
    have he : aSide s (3^(m+1)) p=1 := by simp [aSide,ha]
    omega
  · obtain ⟨p,hp,he,hu⟩:=h
    have hh := Finset.single_le_sum (f := eSide s (3^(m+1)) D) (fun b _ => Nat.zero_le _) hp
    have hc : ¬ (hitNeighbors D p).card≤1 := fun h => hu (unique_of_small D p h)
    have hf : eSide s (3^(m+1)) D p=(hitNeighbors D p).card-1 := by simp [eSide,he]
    omega

theorem global_side_budget (m : Nat) (hm : 1≤m) (D : Finset Cell)
    (hsub : D⊆cells (m+1)) (hdom : dominates (m+1) D) :
    4≤2*defectMass m D+surplusMass m D := by
  have hs : 3*((3^m:Nat):Int)=3^(m+1) := by simp [pow_succ,Int.mul_comm]
  have hL : 0<(3:Nat)^m := Nat.pow_pos (by decide)
  have ht := side_sum_one .top m (3^m) D hs hL hsub hdom
  have hb := side_sum_one .bottom m (3^m) D hs hL hsub hdom
  have hl := side_sum_one .left m (3^m) D hs hL hsub hdom
  have hr := side_sum_one .right m (3^m) D hs hL hsub hdom
  have hA : (∑ q ∈ D, aScore (3^(m+1)) q)≤defectMass m D+defectMass m D := by
    unfold defectMass
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro q hq
    have hh := aScore_le_defect m hm q (hsub hq)
    omega
  have hE : (∑ p ∈ ports m, eScore (3^(m+1)) D p)≤surplusMass m D := by
    unfold surplusMass
    apply Finset.sum_le_sum
    rintro ⟨x,y⟩ hp
    have hmod : (3:Int)^(m+1)%3=0 := by rw [pow_succ]; omega
    exact eScore_le_surplus _ D x y (size_ge_nine m hm) hmod
  simp only [aScore,Finset.sum_add_distrib] at hA
  simp only [eScore,Finset.sum_add_distrib] at hE
  omega

theorem small_budget (m : Nat) (hm : 1≤m) (D : Finset Cell)
    (hsub : D⊆cells (m+1)) (hdom : dominates (m+1) D) (hsmall : D.card≤2*8^m+1) :
    defectMass m D=2 ∧ surplusMass m D=0 := by
  have h := exact_budget m D hsub hdom
  have hh := global_side_budget m hm D hsub hdom
  omega

theorem selected_side (s : Side) (m : Nat) (D : Finset Cell)
    (hsub : D⊆cells (m+1)) (hdom : dominates (m+1) D) (hE : surplusMass m D=0) :
    ∃ p∈D, sideA s (3^(m+1)) p := by
  have hs : 3*((3^m:Nat):Int)=3^(m+1) := by simp [pow_succ,Int.mul_comm]
  have hL : 0<(3:Nat)^m := Nat.pow_pos (by decide)
  rcases side_witness s m (3^m) D hs hL hsub hdom with h|h
  · exact h
  · obtain ⟨p,hp,_,hu⟩:=h
    have hh := surplus_single m D p hp
    exact False.elim (hu (unique_of_small D p (by omega)))

/-- Three distinct degree-one witnesses already exhaust more than two units. -/
theorem three_bad_impossible (m : Nat) (D : Finset Cell) (q r t : Cell)
    (hq : q∈D) (hr : r∈D) (ht : t∈D)
    (hqr : q≠r) (hqt : q≠t) (hrt : r≠t)
    (dq : (portNeighbors m q).card=1) (dr : (portNeighbors m r).card=1)
    (dt : (portNeighbors m t).card=1) (hA : defectMass m D=2) : False := by
  classical
  have hsub : ({q,r,t}:Finset Cell)⊆D := by
    intro p hp
    simp at hp
    rcases hp with h|h|h
    · simpa [h] using hq
    · simpa [h] using hr
    · simpa [h] using ht
  have hle : (∑ x ∈ ({q,r,t}:Finset Cell), (2-(portNeighbors m x).card)) ≤ defectMass m D := by
    unfold defectMass
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le _)
  have hnq : q∉({r,t}:Finset Cell) := by simp [hqr,hqt]
  have hnr : r∉({t}:Finset Cell) := by simpa using hrt
  rw [Finset.sum_insert hnq,Finset.sum_insert hnr,Finset.sum_singleton,dq,dr,dt] at hle
  omega

theorem hole_port_degree (m : Nat) (hm : 1≤m) (h : ((2,4):Cell)∈cells (m+1)) :
    (portNeighbors m (2,4)).card=1 := by
  classical
  have hv := (mem_cells _ _ _).mp h
  have hp : ((2,4):Cell)∈ports m := (ports_mem _ _ _).mpr ⟨hv.1,by simp [portResid]⟩
  have he : portNeighbors m (2,4)={(2,4)} := by
    ext p
    constructor
    · intro hh
      rcases p with ⟨u,v⟩
      have hx := (portNeighbors_mem _ _ _).mp hh
      have hv := (ports_mem _ _ _).mp hx.1
      have hr := hv.2
      have ht := hx.2
      unfold portResid at hr
      simp [hit,adjacent,Prod.mk.injEq] at ht
      have hc : (u=2 ∧ v=4) ∨ (u=3 ∧ v=4) := by omega
      rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp
      · have bad : valid m 1 1 := hv.1
        cases m with
        | zero => omega
        | succ m => exact False.elim (bad.2 ⟨by decide,by decide⟩)
    · intro hh
      rw [Finset.mem_singleton.mp hh]
      exact (portNeighbors_mem _ _ _).mpr ⟨hp,Or.inl rfl⟩
  rw [he]
  simp

/-- Once a corner defect is placed at (0,1), the other deficit must
    serve the opposite side and cannot pay for the forbidden local ports. -/
theorem canonical_small_impossible (m : Nat) (hm : 1≤m) (D : Finset Cell)
    (hsub : D⊆cells (m+1)) (hdom : dominates (m+1) D)
    (hsmall : D.card≤2*8^m+1) (west : (0,1)∈D) : False := by
  obtain ⟨hA,hE⟩ := small_budget m hm D hsub hdom hsmall
  obtain ⟨⟨x,y⟩,hb,hside⟩ := selected_side .bottom m D hsub hdom hE
  have db := sideA_degree _ _ _ (hsub hb) hside
  have dw := outer_port_degree m 0 1 (hsub west) (by omega)
  have hs := size_ge_nine m hm
  have hbcoord : y=3^(m+1)-1 ∨ y=3^(m+1)-2 := by
    simp [sideA,topA,orient,Prod.mk.injEq] at hside
    omega
  have hwb : ((0,1):Cell)≠(x,y) := by
    intro he
    have hy := congrArg Prod.snd he
    dsimp at hy
    omega
  have noThird : ∀ q∈D, (portNeighbors m q).card=1 → q=(0,1) ∨ q=(x,y) := by
    intro q hq dq
    by_cases hq1 : q=(0,1)
    · exact Or.inl hq1
    by_cases hq2 : q=(x,y)
    · exact Or.inr hq2
    exact False.elim (three_bad_impossible m D (0,1) (x,y) q west hb hq hwb
      (Ne.symm hq1) (Ne.symm hq2) dw db dq hA)
  have unique : ∀ p∈ports m, uniqueHit D p := by
    intro p hp
    have h := surplus_single m D p hp
    exact unique_of_small D p (by omega)
  have north : (1,0)∉D := by
    intro hd
    have dd := outer_port_degree m 1 0 (hsub hd) (by omega)
    rcases noThird _ hd dd with he|he
    · exact (by decide : ((1,0):Cell)≠(0,1)) he
    · have hy := congrArg Prod.snd he
      dsimp at hy
      omega
  have wn : (0,4)∉D := by
    intro hd
    have dd := outer_port_degree m 0 4 (hsub hd) (by omega)
    rcases noThird _ hd dd with he|he
    · exact (by decide : ((0,4):Cell)≠(0,1)) he
    · have hy := congrArg Prod.snd he
      dsimp at hy
      omega
  have en : (2,4)∉D := by
    intro hd
    have dd := hole_port_degree m hm (hsub hd)
    rcases noThird _ hd dd with he|he
    · exact (by decide : ((2,4):Cell)≠(0,1)) he
    · have hy := congrArg Prod.snd he
      dsimp at hy
      omega
  exact local_corner_impossible m hm D hsub hdom unique west north wn en

theorem some_left_corner (m : Nat) (hm : 1≤m) (D : Finset Cell)
    (hsub : D⊆cells (m+1)) (hdom : dominates (m+1) D)
    (hsmall : D.card≤2*8^m+1) :
    (0,1)∈D ∨ (1,0)∈D ∨ (0,3^(m+1)-2)∈D ∨ (1,3^(m+1)-1)∈D := by
  obtain ⟨hA,hE⟩ := small_budget m hm D hsub hdom hsmall
  obtain ⟨⟨tx,ty⟩,ht,hta⟩:=selected_side .top m D hsub hdom hE
  obtain ⟨⟨bx,byy⟩,hb,hba⟩:=selected_side .bottom m D hsub hdom hE
  obtain ⟨⟨lx,ly⟩,hl,hla⟩:=selected_side .left m D hsub hdom hE
  have dt := sideA_degree _ _ _ (hsub ht) hta
  have db := sideA_degree _ _ _ (hsub hb) hba
  have dl := sideA_degree _ _ _ (hsub hl) hla
  have hs := size_ge_nine m hm
  have htb : ((tx,ty):Cell)≠(bx,byy) := by
    intro he
    have hy := congrArg Prod.snd he
    dsimp at hy
    simp [sideA,topA,orient,Prod.mk.injEq] at hta hba
    omega
  have hlEq : ((lx,ly):Cell)=(tx,ty) ∨ ((lx,ly):Cell)=(bx,byy) := by
    by_cases he : ((lx,ly):Cell)=(tx,ty)
    · exact Or.inl he
    by_cases he' : ((lx,ly):Cell)=(bx,byy)
    · exact Or.inr he'
    exact False.elim (three_bad_impossible m D (tx,ty) (bx,byy) (lx,ly)
      ht hb hl htb (Ne.symm he) (Ne.symm he') dt db dl hA)
  have coord : (lx=0 ∧ ly=1) ∨ (lx=1 ∧ ly=0) ∨
    (lx=0 ∧ ly=3^(m+1)-2) ∨ (lx=1 ∧ ly=3^(m+1)-1) := by
    simp [sideA,topA,orient,Prod.mk.injEq] at hta hba hla hlEq
    omega
  rcases coord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl hl
  · exact Or.inr (Or.inl hl)
  · exact Or.inr (Or.inr (Or.inl hl))
  · exact Or.inr (Or.inr (Or.inr hl))

theorem lower_all (m : Nat) (hm : 1≤m) (D : Finset Cell)
    (hsub : D⊆cells (m+1)) (hdom : dominates (m+1) D) :
    2*8^m+2≤D.card := by
  by_contra hn
  have small : D.card≤2*8^m+1 := by omega
  rcases some_left_corner m hm D hsub hdom small with h|h|h|h
  · exact canonical_small_impossible m hm D hsub hdom small h
  · let D' := orientSet .left (3^(m+1)) D
    have hw : ((0,1):Cell)∈D' := by
      dsimp [D']
      rw [orient_set_mem]
      exact h
    exact canonical_small_impossible m hm D' (orient_subset _ _ _ hsub)
      (orient_dominates _ _ _ hdom) (by simpa [D',orient_set_card] using small) hw
  · let D' := orientSet .bottom (3^(m+1)) D
    have hw : ((0,1):Cell)∈D' := by
      dsimp [D']
      rw [orient_set_mem]
      have he : (3:Int)^(m+1)-1-1=3^(m+1)-2 := by omega
      simpa [orient,he] using h
    exact canonical_small_impossible m hm D' (orient_subset _ _ _ hsub)
      (orient_dominates _ _ _ hdom) (by simpa [D',orient_set_card] using small) hw
  · let D' := orientSet .left (3^(m+1)) (orientSet .bottom (3^(m+1)) D)
    have hw : ((0,1):Cell)∈D' := by
      dsimp [D']
      rw [orient_set_mem,orient_set_mem]
      simpa [orient] using h
    exact canonical_small_impossible m hm D' (orient_subset _ _ _ (orient_subset _ _ _ hsub))
      (orient_dominates _ _ _ (orient_dominates _ _ _ hdom))
      (by simpa [D',orient_set_card] using small) hw

def exactMinimum (n k : Nat) : Prop :=
  (∀ D : Finset Cell, D ⊆ cells n → dominates n D → k ≤ D.card) ∧
    ∃ D : Finset Cell, D ⊆ cells n ∧ dominates n D ∧ independent D ∧ D.card=k

theorem exponent_equiv (m : Nat) : 2*8^m=2^(3*(m+1)-2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have he : 3*(m+1+1)-2=(3*(m+1)-2)+3 := by omega
    rw [he,pow_add (2:Nat) (3*(m+1)-2) 3,←ih,pow_succ]
    omega

/-- Both clauses of the original A291775 formal statement. -/
theorem main : ∀ n : Nat, 2≤n → exactMinimum n (2^(3*n-2)+2) := by
  intro n hn
  cases n with
  | zero => omega
  | succ m =>
    have hm : 1≤m := by omega
    change exactMinimum (m+1) (2^(3*(m+1)-2)+2)
    rw [←exponent_equiv m]
    exact ⟨fun D hsub hdom => lower_all m hm D hsub hdom,upper_all m⟩

#print axioms lower_all
#print axioms main

#print axioms global_side_budget
#print axioms small_budget

#print axioms side_witness
#print axioms orient_cells
#print axioms orient_ports

#print axioms local_corner_impossible

#print axioms outer_port_degree
#print axioms no_zero_budget
#print axioms base_plus_one

#print axioms incidence_sum
#print axioms exact_budget
#print axioms base_lower

#print axioms ports_card
#print axioms port_pair
#print axioms port_degree_le_two
#print axioms top_port_degree

#print axioms top_boundary_obstruction

#print axioms cells_card
#print axioms upper_all

#print axioms mem_cells
#print axioms valid_bounds
#print axioms valid_predecessor
#print axioms valid_successor

end RecursivePerforated.Geometry
