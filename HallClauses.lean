module

public import HallFixedLabel

@[expose] public section

namespace RecursivePerforated.FixedCorner
variable {P A : Type*}
-- Positive demands have one or two admissible port variables.
def unaryPos (need : A → Prop) (touch : A → P → Prop) (p : P) : Prop :=
  ∃ a, need a ∧ touch a p ∧ ∀ q, touch a q → q=p
def binaryPos (need : A → Prop) (touch : A → P → Prop) (p q : P) : Prop :=
  p≠q ∧ ∃ a, need a ∧ touch a p ∧ touch a q ∧ ∀ r, touch a r → r=p ∨ r=q
def rawOK (need : A → Prop) (touch : A → P → Prop)
    (ban : P → Prop) (neg : P → P → Prop) (x : P → Prop) : Prop :=
  (∀ a, need a → ∃ p, touch a p ∧ x p) ∧
  (∀ p, ban p → ¬x p) ∧ (∀ p q, neg p q → ¬(x p ∧ x q))
def clauseOK (need : A → Prop) (touch : A → P → Prop)
    (ban : P → Prop) (neg : P → P → Prop) (x : P → Prop) : Prop :=
  (∀ p, unaryPos need touch p → x p) ∧
  (∀ p q, binaryPos need touch p q → x p ∨ x q) ∧
  (∀ p, ban p → ¬x p) ∧ (∀ p q, neg p q → ¬(x p ∧ x q))

theorem clauses_exact (need : A → Prop) (touch : A → P → Prop)
    (ban : P → Prop) (neg : P → P → Prop) (x : P → Prop)
    (hn : ∀ a, ∃ p, touch a p)
    (ht : ∀ a, ∃ p q, ∀ r, touch a r → r=p ∨ r=q) :
    rawOK need touch ban neg x ↔ clauseOK need touch ban neg x := by
  classical
  constructor
  · intro h
    refine ⟨?_,?_,h.2.1,h.2.2⟩
    · rintro p ⟨a,ha,_,hp⟩
      obtain ⟨r,hr,hx⟩ := h.1 a ha
      simpa [hp r hr] using hx
    · rintro p q ⟨_,a,ha,_,_,hp⟩
      obtain ⟨r,hr,hx⟩ := h.1 a ha
      rcases hp r hr with h | h
      · exact Or.inl (h ▸ hx)
      · exact Or.inr (h ▸ hx)
  · intro h
    refine ⟨?_,h.2.2.1,h.2.2.2⟩
    intro a ha
    obtain ⟨p,hp⟩ := hn a
    by_cases hsingle : ∀ q, touch a q → q=p
    · exact ⟨p,hp,h.1 p ⟨a,ha,hp,hsingle⟩⟩
    · push_neg at hsingle
      obtain ⟨q,hq,hne⟩ := hsingle
      obtain ⟨u,v,huv⟩ := ht a
      have hh : ∀ r, touch a r → r=p ∨ r=q := by
        intro r hr
        rcases huv p hp with e1|e1 <;> rcases huv q hq with e2|e2 <;>
          rcases huv r hr with e3|e3 <;> subst_vars <;> tauto
      rcases h.2.1 p q ⟨Ne.symm hne,a,ha,hp,hq,hh⟩ with hx|hx
      · exact ⟨p,hp,hx⟩
      · exact ⟨q,hq,hx⟩

def flip (L x : P → Prop) (p : P) : Prop := chosen L (fun v => ¬L v) x p
theorem flip_involutive (L x : P → Prop) (p : P) : flip L (flip L x) p ↔ x p := by
  classical
  unfold flip chosen
  tauto

def one (L pos ban : P → Prop) (p : P) : Prop :=
  (L p ∧ pos p) ∨ (¬L p ∧ ban p)
def zero (L pos ban : P → Prop) (p : P) : Prop :=
  (¬L p ∧ pos p) ∨ (L p ∧ ban p)
def arrows (L : P → Prop) (pos neg : P → P → Prop) (p q : P) : Prop :=
  (¬L p ∧ L q ∧ (pos p q ∨ pos q p)) ∨
  (L p ∧ ¬L q ∧ (neg p q ∨ neg q p))

theorem flip_exact (L pos ban : P → Prop) (pair neg : P → P → Prop)
    (y : P → Prop)
    (hp : ∀ p q, pair p q → (L p ↔ ¬L q))
    (hn : ∀ p q, neg p q → (L p ↔ ¬L q)) :
    ((∀ p, pos p → flip L y p) ∧
    (∀ p q, pair p q → flip L y p ∨ flip L y q) ∧
    (∀ p, ban p → ¬flip L y p) ∧
    (∀ p q, neg p q → ¬(flip L y p ∧ flip L y q))) ↔
    feasible (arrows L pair neg) (one L pos ban) (zero L pos ban) y := by
  classical
  unfold feasible one zero arrows
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    refine ⟨?_,?_,?_⟩
    · intro p h; have a := h1 p; have b := h3 p; unfold flip chosen at a b; tauto
    · intro p h; have a := h1 p; have b := h3 p; unfold flip chosen at a b; tauto
    · intro p q h hy
      rcases h with ⟨hl,hr,h⟩|⟨hl,hr,h⟩
      · have a := h2 p q; have b := h2 q p; unfold flip chosen at a b; tauto
      · have a := h4 p q; have b := h4 q p; unfold flip chosen at a b; tauto
  · rintro ⟨h1,h2,h3⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro p h; have a := h1 p; have b := h2 p; unfold flip chosen; tauto
    · intro p q h
      have a := hp p q h; have b := h3 p q; have c := h3 q p
      unfold flip chosen
      tauto
    · intro p h; have a := h1 p; have b := h2 p; unfold flip chosen; tauto
    · intro p q h
      have a := hn p q h; have b := h3 p q; have c := h3 q p
      unfold flip chosen
      tauto

end RecursivePerforated.FixedCorner
#print axioms RecursivePerforated.FixedCorner.clauses_exact
#print axioms RecursivePerforated.FixedCorner.flip_exact
