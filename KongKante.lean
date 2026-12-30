import KongWege

/- Eine terminale Komponente geordneter Paare. Ein Wort kleinsten
   Ranges unter den Fixierern der Startkante trennt nur diese Kante. -/
namespace Lift
open Classical
noncomputable section
variable {Q A C : Type} {d : DFA Q A} {p : Q → C}

def paarBild (d : DFA Q A) (w : List A) (e : Q × Q) :=
  (lauf d w e.1,lauf d w e.2)
def von (d : DFA Q A) (e t : Q × Q) := ∃ w, paarBild d w e = t
def getrennt (p : Q → C) (e : Q × Q) := p e.1 = p e.2 ∧ e.1 ≠ e.2
def kern (d : DFA Q A) (e : Q × Q) (x y : Q) := x ≠ y ∧ von d e (x,y)
def Ende (d : DFA Q A) (e : Q × Q) :=
  ∀ t, von d e t → t.1 ≠ t.2 → von d t e
def bild (d : DFA Q A) (w : List A) (y : Q) := ∃ x, lauf d w x = y

theorem paarAnhang (d : DFA Q A) (w v : List A) (e : Q × Q) :
    paarBild d (w++v) e = paarBild d v (paarBild d w e) := by
  simp [paarBild,anhang]

theorem vonRefl (d : DFA Q A) (e : Q × Q) : von d e e := ⟨[],rfl⟩

theorem vonTrans {e t u : Q × Q} (h : von d e t) (b : von d t u) : von d e u := by
  obtain ⟨w,rfl⟩ := h
  obtain ⟨v,rfl⟩ := b
  exact ⟨w++v,paarAnhang d w v e⟩

theorem vonBlock (b : BlockStabil d p) {e t : Q × Q}
    (h : von d e t) (a : p e.1 = p e.2) : p t.1 = p t.2 := by
  obtain ⟨w,rfl⟩ := h
  exact blockLauf b w a

theorem endeEx [Raum Q] (b : BlockStabil d p) (g : ∃ t, getrennt p t) :
    ∃ e, getrennt p e ∧ Ende d e := by
  obtain ⟨e,he,h⟩ := kleinste (fun e => zahl (von d e)) g
  refine ⟨e,he,?_⟩
  intro t r ne
  exact voll (fun _ q => vonTrans r q) (h t ⟨vonBlock b r he.1,ne⟩) (vonRefl d e)

theorem rangLe [Raum Q] (d : DFA Q A) (w v : List A) :
    zahl (bild d (w++v)) ≤ zahl (bild d w) := by
  apply bildLe (lauf d v)
  rintro y ⟨x,rfl⟩
  exact ⟨_,⟨x,rfl⟩,(anhang d w v x).symm⟩

theorem identitaet [Raum Q] (a : Aper d) (w v : List A)
    (h : zahl (bild d w) ≤ zahl (bild d (w++v++w))) (x : Q) (b : bild d w x) :
    lauf d (v++w) x = x := by
  have r : ∀ y, bild d (w++v++w) y → bild d w y := by
    rintro y ⟨z,rfl⟩
    exact ⟨_,(anhang d (w++v) w z).symm⟩
  refine fixiert a (v++w) (bild d w) ?_ x b
  intro y ey
  obtain ⟨z,rfl⟩ := voll r h ey
  exact ⟨_,⟨z,rfl⟩,by rw [List.append_assoc,anhang d w (v++w)]⟩

theorem isoliert [Raum Q] (a : Aper d) {e : Q × Q} (t : Ende d e) :
    ∃ w, paarBild d w e = e ∧
      ∀ x y, kern d e x y → lauf d w x = lauf d w y ∨
        (lauf d w x,lauf d w y) = e := by
  have os : ∃ w, paarBild d w e = e := ⟨[],rfl⟩
  obtain ⟨w,b,h⟩ := kleinste (fun w => zahl (bild d w)) os
  refine ⟨w,b,?_⟩
  rintro x y ⟨_,⟨v,r⟩⟩
  by_cases f : lauf d w x = lauf d w y
  · exact .inl f
  apply Or.inr
  have j : paarBild d (w++v++w) e = (lauf d w x,lauf d w y) := by
    rw [paarAnhang,paarAnhang,b,r]
    rfl
  obtain ⟨u,eu⟩ := t _ ⟨_,j⟩ f
  have low := h (w++v++w++u) (by rw [paarAnhang,j,eu])
  have le := Nat.le_trans low (rangLe d (w++v++w) u)
  have f1 : bild d w e.1 := ⟨e.1,congrArg Prod.fst b⟩
  have f2 : bild d w e.2 := ⟨e.2,congrArg Prod.snd b⟩
  rw [← j,List.append_assoc,paarAnhang,b]
  exact Prod.ext (identitaet a w v le _ f1) (identitaet a w v le _ f2)

theorem kernLauf {e : Q × Q} (w : List A) {x y : Q} (h : kern d e x y) :
    lauf d w x = lauf d w y ∨ kern d e (lauf d w x) (lauf d w y) := by
  by_cases b : lauf d w x = lauf d w y
  · exact .inl b
  · exact .inr ⟨b,vonTrans h.2 ⟨w,rfl⟩⟩

end
end Lift
