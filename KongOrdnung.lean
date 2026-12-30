import KongKante

namespace Lift
open Classical
noncomputable section
variable {Q A C : Type} {d : DFA Q A} {p : Q → C}

def Verfeinert (d : DFA Q A) (p : Q → C) (r : Q → Q → Prop) :=
  Equivalence r ∧ Stabil d r ∧ ∀ x y, r x y → p x = p y
def Atom (d : DFA Q A) (p : Q → C) :=
  ∀ r, Verfeinert d p r → (∃ x y, r x y ∧ x ≠ y) → ∀ x y, p x = p y → r x y

structure Ordnung (d : DFA Q A) (p : Q → C) where
  le : Q → Q → Prop
  refl : ∀ x, le x x
  anti : ∀ x y, le x y → le y x → x = y
  trans : ∀ x y z, le x y → le y z → le x z
  stab : Stabil d le
  innen : ∀ x y, le x y → p x = p y
  zus : ∀ R : Q → Prop, (∀ x y, le x y → (R x ↔ R y)) →
      ∀ x y, p x = p y → R x → R y

def dual (O : Ordnung d p) : Ordnung d p where
  le x y := O.le y x
  refl := O.refl
  anti x y a b := O.anti x y b a
  trans x y z a b := O.trans z y x b a
  stab x y a g := O.stab y x a g
  innen x y e := (O.innen y x e).symm
  zus R h := O.zus R (fun x y e => (h y x e).symm)

inductive Zug (r : Q → Q → Prop) : Q → Q → Prop
  | start (x : Q) : Zug r x x
  | weiter {x y z : Q} : r x y → Zug r y z → Zug r x z

variable {r : Q → Q → Prop}

theorem Zug.trans {x y z : Q} (h : Zug r x y) (b : Zug r y z) : Zug r x z := by
  induction h with
  | start => exact b
  | weiter a _ ih => exact .weiter a (ih b)

theorem Zug.bild {s : Q → Q → Prop} (f : Q → Q)
    (e : ∀ x y, r x y → f x = f y ∨ s (f x) (f y)) {x y : Q}
    (h : Zug r x y) : Zug s (f x) (f y) := by
  induction h with
  | start => exact .start _
  | weiter a _ ih =>
    rcases e _ _ a with b|b
    · rw [b]
      exact ih
    · exact .weiter b ih

theorem Zug.weitergabe {R : Q → Prop} (s : ∀ x y, r x y → (R x ↔ R y))
    {x y : Q} (h : Zug r x y) : R x ↔ R y := by
  induction h with
  | start => exact Iff.rfl
  | weiter a _ ih => exact (s _ _ a).trans ih

theorem Zug.intern (s : ∀ x y, r x y → p x = p y)
    {x y : Q} (h : Zug r x y) : p x = p y := by
  induction h with
  | start => rfl
  | weiter a _ ih => exact (s _ _ a).trans ih

theorem keinRueckweg [Raum Q] (a : Aper d) {e : Q × Q} (ne : e.1 ≠ e.2)
    (t : Ende d e) {x y : Q} (h : kern d e x y) (g : Zug (kern d e) y x) : False := by
  obtain ⟨w,b,f⟩ := isoliert a t
  obtain ⟨v,j⟩ := t (x,y) h.2 h.1
  have e1 : lauf d (v++w) x = e.1 :=
    congrArg Prod.fst (show paarBild d (v++w) (x,y) = e by rw [paarAnhang,j,b])
  have e2 : lauf d (v++w) y = e.2 :=
    congrArg Prod.snd (show paarBild d (v++w) (x,y) = e by rw [paarAnhang,j,b])
  let R (u : Q) := lauf d (v++w) u = e.2
  have forward : ∀ i j, kern d e i j → R i → R j := by
    intro i j ij hi
    unfold R at hi ⊢
    rw [anhang] at hi ⊢
    rcases kernLauf v ij with q|q
    · rw [← q]
      exact hi
    · rcases f _ _ q with r|r
      · exact r.symm.trans hi
      · exact congrArg Prod.snd r
  have vorschub : ∀ l m, Zug (kern d e) l m → R l → R m := by
    intro l m h
    induction h with
    | start => exact id
    | weiter q _ ih => exact fun u => ih (forward _ _ q u)
  exact ne (e1.symm.trans (vorschub _ _ g e2))

theorem ordnungEx [Raum Q] (a : Aper d) (s : BlockStabil d p) (atom : Atom d p)
    (v : ∃ t, getrennt p t) : Nonempty (Ordnung d p) := by
  obtain ⟨e,g,t⟩ := endeEx s v
  let k := kern d e
  let u (x y : Q) := k x y ∨ k y x
  have innen : ∀ x y, k x y → p x = p y := fun x y h =>
    vonBlock s (e:=e) (t:=(x,y)) h.2 g.1
  have sym : ∀ x y, u x y → u y x := fun _ _ z => Or.symm z
  have equiv : Equivalence (Zug u) := by
    refine ⟨Zug.start,?_,fun a b => a.trans b⟩
    intro x y h
    induction h with
    | start => exact .start _
    | weiter r _ ih => exact ih.trans (.weiter (sym _ _ r) (.start _))
  have pf : Verfeinert d p (Zug u) := by
    refine ⟨equiv,?_,fun _ _ h => Zug.intern ?_ h⟩
    · intro x y l h
      refine Zug.bild (fun i => d i l) ?_ h
      intro i j r
      rcases r with r|r
      · exact (kernLauf [l] r).imp id Or.inl
      · exact (kernLauf [l] r).imp Eq.symm Or.inr
    · exact fun x y r => r.elim (innen x y) (fun v => (innen y x v).symm)
  have ex : ∃ x y, Zug u x y ∧ x ≠ y :=
    ⟨e.1,e.2,.weiter (.inl ⟨g.2,vonRefl d e⟩) (.start _),g.2⟩
  refine ⟨⟨Zug k,Zug.start,?_,fun _ _ _ l r => l.trans r,?_,
    fun _ _ h => Zug.intern innen h,?_⟩⟩
  · intro x y h r
    cases h with
    | start => rfl
    | weiter m z => exact False.elim (keinRueckweg a g.2 t m (z.trans r))
  · intro x y l h
    exact Zug.bild (fun i => d i l) (fun _ _ b => kernLauf [l] b) h
  · intro R hr x y q
    have hu : ∀ i j, u i j → (R i ↔ R j) := by
      intro i j z
      rcases z with z|z
      · exact hr i j (.weiter z (.start _))
      · exact (hr j i (.weiter z (.start _))).symm
    exact (Zug.weitergabe hu (atom _ pf ex x y q)).mp

end
end Lift
