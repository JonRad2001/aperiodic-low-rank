import KongMin

/- Auswahl unterhalb der wahren Bilder. Je Buchstabe und Klasse
   erzwingen wir eine Vereinigung, sobald eine möglich ist. -/
namespace Lift
open Classical
noncomputable section
variable {Q A C : Type} {d : DFA Q A} {p : Q → C}

def InjAuf (r : Q → Prop) (f : Q → Q) :=
  ∀ x y, r x → r y → f x = f y → x = y

namespace Ordnung
variable (O : Ordnung d p)

def trifft (c : C) (a : A) (z : Q) :=
  ∃ x y, O.Mins c x ∧ O.Mins c y ∧ x ≠ y ∧ O.le z (d x a) ∧ O.le z (d y a)

structure Wahl where
  proj : DFA Q A
  min : ∀ x a, O.Min (proj x a)
  treu : ∀ x a, O.le (proj x a) (d x a)
  sperre : ∀ c a, InjAuf (O.Mins c) (fun x => proj x a) → ∀ z, ¬O.trifft c a z

theorem wahlEx [Raum Q] (s : Surj p) : Nonempty O.Wahl := by
  have kandidaten : ∀ c a, ∃ z, O.Min z ∧ ((∃ y, O.trifft c a y) → O.trifft c a z) := by
    intro c a
    by_cases b : ∃ y, O.trifft c a y
    · obtain ⟨y,x,t,hx,ht,q,f,g⟩ := b
      obtain ⟨z,u,h⟩ := O.unten y
      exact ⟨z,h,fun _ => ⟨x,t,hx,ht,q,O.trans _ _ _ u f,O.trans _ _ _ u g⟩⟩
    · obtain ⟨z,h⟩ := O.existiert s c
      exact ⟨z,h.2,fun e => False.elim (b e)⟩
  let k (c : C) (a : A) := choose (kandidaten c a)
  let f (x : Q) (a : A) :=
    if O.le (k (p x) a) (d x a) then k (p x) a else choose (O.unten (d x a))
  have gut : ∀ x a, O.Min (f x a) ∧ O.le (f x a) (d x a) := by
    intro x a
    unfold f
    split
    · exact ⟨(choose_spec (kandidaten (p x) a)).1,by assumption⟩
    · exact (choose_spec (O.unten (d x a))).symm
  refine ⟨⟨f,fun x a => (gut x a).1,fun x a => (gut x a).2,?_⟩⟩
  intro c a j z h
  obtain ⟨x,y,hx,hy,b,u,v⟩ := (choose_spec (kandidaten c a)).2 ⟨z,h⟩
  change O.le (k c a) (d x a) at u
  change O.le (k c a) (d y a) at v
  apply b
  apply j x y hx hy
  simp only [f,hx.1,hy.1,if_pos u,if_pos v]

namespace Wahl
variable {O : Ordnung d p} (D : O.Wahl)

theorem gleicherBlock (x : Q) (a : A) : p (D.proj x a) = p (d x a) :=
  O.innen _ _ (D.treu x a)

theorem stabil (b : BlockStabil d p) : BlockStabil D.proj p := by
  intro x y a e
  exact (D.gleicherBlock x a).trans ((b x y a e).trans (D.gleicherBlock y a).symm)

theorem verfolgt (w : List A) {x y : Q} (h : O.le x y) :
    O.le (lauf D.proj w x) (lauf d w y) := by
  induction w generalizing x y with
  | nil => exact h
  | cons a w ih => exact ih (O.trans _ _ _ (D.treu x a) (O.stab _ _ a h))

theorem untenBleibt (w : List A) {x : Q} (h : O.Min x) : O.Min (lauf D.proj w x) := by
  induction w generalizing x with
  | nil => exact h
  | cons a w ih => exact ih (D.min x a)

theorem echt [Raum Q] {a : A} {c : C} (m : 2 ≤ O.m c)
    (j : InjAuf (O.Mins c) (fun x => D.proj x a)) {x : Q} (h : O.Mins c x)
    (form : O.Min (d x a) ∨ (dual O).Min (d x a)) : D.proj x a = d x a := by
  rcases form with b|b
  · exact (b _ (D.treu x a)).symm
  obtain ⟨y,u,hy,ne,v,w⟩ := O.nachbar h m
  have t : d x a = d u a := b _ (O.stab _ _ a v)
  have f : O.le (d y a) (d x a) := t.symm ▸ O.stab _ _ a w
  exact False.elim (D.sperre c a j (d y a) ⟨y,x,hy,h,ne,O.refl _,f⟩)

theorem moeglich [Raum Q] (a : Aper d) (s : Stark d) (u : Surj p) (c : C) :
    ∃ w, Vereinigt D.proj (O.Mins c) w := by
  obtain ⟨x,h⟩ := O.existiert u c
  obtain ⟨w,e⟩ := resetNach a s x
  refine ⟨w,x,?_⟩
  intro y _
  have g := D.verfolgt w (O.refl y)
  rw [e] at g
  exact (h.2 _ g).symm

theorem schranke [Raum Q] {w : List A} {c : C}
    (h : Vereinigt D.proj (O.Mins c) w) :
    ∃ z, ∀ x, p x = c → O.le z (lauf d w x) := by
  obtain ⟨z,e⟩ := h
  refine ⟨z,?_⟩
  intro x hx
  obtain ⟨y,b,hy⟩ := O.unten x
  have r := D.verfolgt w b
  rwa [e y ⟨(O.innen _ _ b).trans hx,hy⟩] at r

end Wahl
end Ordnung
end
end Lift
