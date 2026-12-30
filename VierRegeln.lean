import Zyklus
import Drehung

/-!
Endliche Zertifikate für VierPaar.md und den gesättigten Fall M=5.
Jede Ausschlussregel ist eine logische Folgerung aus einer Projektion.
Die erzeugten Tabellen enthalten ausschließlich konkrete Zeugen.
-/
namespace VierRegeln

abbrev I := Fin 4

structure Row where
  p : I
  q : I
  r : I
  s : I
  deriving DecidableEq

def read (u : Row) (i : I) : I :=
  match i.val with
  | 0 => u.p
  | 1 => u.q
  | 2 => u.r
  | _ => u.s

def join (u v : Row) : Row := ⟨read v u.p,read v u.q,read v u.r,read v u.s⟩

def same (i : I) : Row := ⟨i,i,i,i⟩

lemma digits : ∀ i : I, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

lemma all4 {P : I → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i := by
  intro i
  rcases digits i with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

lemma join_read (u v : Row) : ∀ i, read (join u v) i = read v (read u i) :=
  all4 rfl rfl rfl rfl

lemma first_read : ∀ i, read ⟨0,1,2,3⟩ i = i := all4 rfl rfl rfl rfl
lemma same_read (j : I) : ∀ i, read (same j) i = j := all4 rfl rfl rfl rfl

inductive Seen (A : Row → Prop) : ℕ → Row → Prop
  | start : Seen A 0 ⟨0,1,2,3⟩
  | step {n u f} : Seen A n u → A f → Seen A (n+1) (join u f)

def runs (f : Row) (x y : I) : Prop :=
  y = x ∨ y = read f x ∨ y = read f (read f x) ∨ y = read f (read f (read f x))

instance (f : Row) (x y : I) : Decidable (runs f x y) := by
  unfold runs
  infer_instance

def Cyclic (f u : Row) (x : I) : Prop :=
  read f x ≠ x ∧
  (read f (read f x) = x ∨ read f (read f (read f x)) = x ∨
    read f (read f (read f (read f x))) = x) ∧
  runs f x u.p ∧ runs f x u.q ∧ runs f x u.r ∧ runs f x u.s

instance (f u : Row) (x : I) : Decidable (Cyclic f u x) := by
  unfold Cyclic
  infer_instance

def Legal (f : Row) : Prop :=
  f.p ≤ 1 ∧ f.q ≤ 2 ∧ ¬ (f.p = 1 ∧ f.q = 0) ∧ ¬ (f.q = 2 ∧ f.r = 1) ∧
  ¬ (f.p = 1 ∧ f.q = 2 ∧ f.r = 0)

instance (f : Row) : Decidable (Legal f) := by
  unfold Legal
  infer_instance

/-- Ein Schnitt auf einzelnen Punkten oder auf geordneten Paaren.
Die beiden Richtungen eines ungeordneten Paares werden mitgeführt. -/
inductive Cut where
  | x1 | x2 | x3 | x5 | x7 | x8 | p18 | p33 | p45

def color (c : Cut) (i : I) : Bool :=
  match c with
  | .x1 => i == 0
  | .x2 => i == 1
  | .x3 => i == 0 || i == 1
  | .x5 => i == 0 || i == 2
  | .x7 => i != 3
  | .x8 => i == 3
  | _ => false

def pair (c : Cut) (i j : I) : Bool :=
  match c with
  | .p18 => i != j && (i.val % 2 == j.val % 2)
  | .p33 => i != j && (i.val / 2 == j.val / 2)
  | .p45 => i.val % 2 != j.val % 2
  | _ => false

def some4 (P : I → Bool) : Bool := P 0 || P 1 || P 2 || P 3

def leaves (c : Cut) (f : Row) : Bool :=
  some4 (fun i => (color c i && !color c (read f i)) ||
    some4 (fun j => pair c i j && !pair c (read f i) (read f j)))

lemma some4_iff (P : I → Bool) : some4 P = true ↔ ∃ i, P i = true := by
  simp only [some4,Bool.or_eq_true]
  constructor
  · rintro (((h | h) | h) | h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  · rintro ⟨i,hi⟩
    rcases digits i with rfl | rfl | rfl | rfl
    · exact .inl (.inl (.inl hi))
    · exact .inl (.inl (.inr hi))
    · exact .inl (.inr hi)
    · exact .inr hi

structure Rules (A : Row → Prop) (m : ℕ) : Prop where
  exit : ∀ c : Cut, ∃ f, A f ∧ leaves c f = true
  one : ∀ {l u}, Seen A l u → ∀ i, u = same i → l < m → False
  two : ∀ {l u t v}, Seen A l u → Seen A t v →
    ∀ i j, u = same i → v = same j → i ≠ j → l ≤ m → t ≤ m → False
  cyc : ∀ {l u f}, Seen A l u → A f → ∀ i, Cyclic f u i → l ≤ m → False

structure Dense (A : Row → Prop) : Prop extends Rules A 5 where
  legal : ∀ {f}, A f → Legal f
  late : ∀ {l u}, Seen A l u → ∀ i, u = same i → l < 5 + i.val → False

def Listed (A : Row → Prop) (B : List Row) : Prop := ∀ f, A f → f ∈ B

def Denied (A : Row → Prop) : List Row → Prop
  | [] => True
  | f :: B => (A f → False) ∧ Denied A B

lemma Denied.no {A : Row → Prop} {B : List Row} (h : Denied A B)
    {f : Row} (mem : f ∈ B) (hf : A f) : False := by
  induction B with
  | nil => exact List.not_mem_nil mem
  | cons g B ih =>
    rw [Denied] at h
    rcases List.mem_cons.mp mem with rfl | m
    · exact h.1 hf
    · exact ih h.2 m

lemma Rules.cut {A : Row → Prop} {B : List Row} {m : ℕ} (u : Rules A m)
    (base : Listed A B) (c : Cut) (bad : Denied A (B.filter (leaves c))) : False := by
  obtain ⟨f,hf,out⟩ := u.exit c
  exact bad.no (List.mem_filter.mpr ⟨base f hf,out⟩) hf

end VierRegeln

