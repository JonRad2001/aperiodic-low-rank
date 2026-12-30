/-
  Elementare Begriffe ohne Zusatzbibliotheken.
  Endlich heißt, dass eine Liste existiert, in der alle Elemente stehen.
-/
namespace Minima

def Endlich (T : Type) := ∃ l : List T, ∀ x, x ∈ l

variable {T U : Type}

theorem endlichFin (n : Nat) : Endlich (Fin n) :=
  ⟨List.finRange n,List.mem_finRange⟩

theorem endlichProd (a : Endlich T) (b : Endlich U) : Endlich (T × U) := by
  obtain ⟨l,h⟩ := a
  obtain ⟨k,g⟩ := b
  refine ⟨l.flatMap (fun x => k.map (fun y => (x,y))),?_⟩
  rintro ⟨x,y⟩
  exact List.mem_flatMap.mpr ⟨x,h x,List.mem_map.mpr ⟨y,g y,rfl⟩⟩

theorem endlichOption (a : Endlich T) : Endlich (Option T) := by
  obtain ⟨l,h⟩ := a
  refine ⟨none::l.map some,?_⟩
  intro x
  cases x with
  | none => exact List.mem_cons.mpr (Or.inl rfl)
  | some t => exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨_,h t,rfl⟩))

theorem endlichSum (a : Endlich T) (b : Endlich U) : Endlich (Sum T U) := by
  obtain ⟨l,h⟩ := a
  obtain ⟨k,g⟩ := b
  refine ⟨l.map .inl ++ k.map .inr,?_⟩
  intro x
  cases x with
  | inl t => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_,h t,rfl⟩))
  | inr u => exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_,g u,rfl⟩))

theorem formen (l : List T) :
    ∃ k : List (T → Prop), ∀ p : T → Prop, (∀ t, p t → t ∈ l) → p ∈ k := by
  induction l with
  | nil =>
    refine ⟨[fun _ => False],?_⟩
    intro p hp
    have e : p = (fun _ => False) := by
      funext t
      exact propext ⟨fun h => List.not_mem_nil (hp t h),False.elim⟩
    rw [e]
    simp
  | cons x l ih =>
    obtain ⟨k,h⟩ := ih
    let add (p : T → Prop) (t : T) := t = x ∨ p t
    refine ⟨k ++ k.map add,?_⟩
    intro p hp
    let q (t : T) := p t ∧ t ≠ x
    have hq : q ∈ k := h q (fun t e => (List.mem_cons.mp (hp t e.1)).resolve_left e.2)
    apply List.mem_append.mpr
    by_cases px : p x
    · apply Or.inr
      refine List.mem_map.mpr ⟨q,hq,?_⟩
      funext t
      apply propext
      by_cases tx : t = x
      · simp [add,q,tx,px]
      · simp [add,q,tx]
    · apply Or.inl
      have ep : p = q := by
        funext t
        exact propext ⟨fun pt => ⟨pt,fun tx => px (tx ▸ pt)⟩,fun qt => qt.1⟩
      rw [ep]
      exact hq

theorem endlichMengen (a : Endlich T) : Endlich (T → Prop) := by
  obtain ⟨l,h⟩ := a
  obtain ⟨k,g⟩ := formen l
  exact ⟨k,fun p => g p (fun t _ => h t)⟩

theorem endlichTeil (a : Endlich T) (p : T → Prop) : Endlich {x : T // p x} := by
  obtain ⟨l,h⟩ := a
  suffices ∃ k : List {x : T // p x}, ∀ y : {x : T // p x}, y.val ∈ l → y ∈ k by
    obtain ⟨k,f⟩ := this
    exact ⟨k,fun y => f y (h y.val)⟩
  clear h
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons t l ih =>
    obtain ⟨k,g⟩ := ih
    by_cases pt : p t
    · refine ⟨⟨t,pt⟩::k,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with e|e
      · exact List.mem_cons.mpr (Or.inl (Subtype.ext e))
      · exact List.mem_cons.mpr (Or.inr (g y e))
    · refine ⟨k,?_⟩
      intro y hy
      exact g y ((List.mem_cons.mp hy).resolve_left (fun e => pt (e ▸ y.property)))

structure Automat (Q A : Type) where
  d : Q → A → Q
  le : Q → Q → Prop

inductive Pfad {Q : Type} (R : Q → Q → Prop) : Q → Q → Prop
  | hin {x y} : R x y → Pfad R x y
  | her {x y} : R x y → Pfad R y x
  | anhang {x y z} : Pfad R x y → Pfad R y z → Pfad R x z

namespace Automat
variable {Q A : Type} (P : Automat Q A)

def lauf (w : List A) (q : Q) := w.foldl P.d q

def pot (w : List A) : Nat → Q → Q
  | 0,q => q
  | n+1,q => P.lauf w (pot w n q)

def Stark := ∀ x y, ∃ w, P.lauf w x = y
def Aperiodisch := ∃ n, ∀ w x, P.pot w n x = P.pot w (n+1) x
def Zusammen := ∀ x y, Pfad P.le x y
def Minimal (x : Q) := ∀ y, P.le y x → x = y
def Maximal (x : Q) := ∀ y, P.le x y → x = y
def Unten (w : List A) := ∃ x, ∀ y, P.le x (P.lauf w y)
def Oben (w : List A) := ∃ x, ∀ y, P.le (P.lauf w y) x
def Reset (w : List A) := ∃ x, ∀ y, P.lauf w y = x

structure Geordnet : Prop where
  refl : ∀ x, P.le x x
  anti : ∀ x y, P.le x y → P.le y x → x = y
  trans : ∀ x y z, P.le x y → P.le y z → P.le x z
  stabil : ∀ x y a, P.le x y → P.le (P.d x a) (P.d y a)

structure Gut : Prop where
  zEndlich : Endlich Q
  aEndlich : Endlich A
  stark : P.Stark
  aper : P.Aperiodisch
  ord : P.Geordnet
  zus : P.Zusammen

theorem laufAnhang (u v : List A) (x : Q) :
    P.lauf (u ++ v) x = P.lauf v (P.lauf u x) := by simp [lauf]

end Automat

def Genau {A : Type} (p : List A → Prop) (h : Nat) :=
  (∃ w, w.length = h ∧ p w) ∧ (∀ w, p w → h ≤ w.length)

/-- Die durch p bezeichneten Punkte sind bijektiv durch M nummeriert. -/
def Anzahl {Q : Type} (p : Q → Prop) (M : Type) :=
  ∃ e : M → Q, (∀ i j, e i = e j → i = j) ∧ (∀ x, p x ↔ ∃ i, x = e i)

end Minima
