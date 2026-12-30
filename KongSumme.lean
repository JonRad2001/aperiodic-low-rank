import KongZahl

namespace Lift
open Classical
noncomputable section
variable {X Y : Type} [Raum X] [Raum Y]

theorem extZ {p q : X → Prop} (e : ∀ x, p x ↔ q x) : zahl p = zahl q :=
  congrArg zahl (funext fun x => propext (e x))

theorem trennung (p q : X → Prop) (h : ∀ x, p x → ¬ q x) :
    zahl (fun x => p x ∨ q x) = zahl p + zahl q := by
  unfold zahl liste
  induction alle X with
  | nil => simp
  | cons x l ih =>
    simp at ih
    by_cases b : p x
    · simp [b,h x b,ih]
      omega
    · by_cases c : q x <;> simp [b,c,ih] <;> omega

theorem disjLe {p q r : X → Prop} (h : ∀ x, p x → ¬ q x)
    (a : ∀ x, p x → r x) (b : ∀ x, q x → r x) :
    zahl p + zahl q ≤ zahl r := by
  rw [← trennung p q h]
  exact mono (fun x t => Or.elim t (a x) (b x))

theorem disjVoll {p q r : X → Prop} (h : ∀ x, p x → ¬ q x)
    (a : ∀ x, p x → r x) (b : ∀ x, q x → r x)
    (s : zahl r ≤ zahl p + zahl q) {x : X} (e : r x) : p x ∨ q x := by
  rw [← trennung p q h] at s
  exact voll (fun y (t : p y ∨ q y) => Or.elim t (a y) (b y)) s e

theorem komplement (p : X → Prop) :
    zahl p + zahl (fun x => ¬p x) = anzahl X := by
  rw [← trennung _ _ (fun _ a b => b a)]
  exact extZ (fun x => iff_true_intro (em (p x)))

def summe (f : X → Nat) := ((alle X).map f).sum

theorem sumAdd (f g : X → Nat) :
    summe (fun x => f x + g x) = summe f + summe g := by
  unfold summe
  induction alle X with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem sumFest (X : Type) [Raum X] (k : Nat) :
    summe (fun _ : X => k) = anzahl X * k := by
  rw [alleAnzahl]
  unfold summe
  induction alle X with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul]
    omega

theorem sumMono {f g : X → Nat} (h : ∀ x, f x ≤ g x) : summe f ≤ summe g := by
  unfold summe
  induction alle X with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h x) ih

def wert (p : X → Prop) (x : X) := if p x then 1 else 0

theorem sumWert (p : X → Prop) : summe (wert p) = zahl p := by
  unfold summe zahl liste
  induction alle X with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    by_cases e : p x <;> simp [wert,e]
    omega

def fach (f : X → Y) (p : X → Prop) (y : Y) (x : X) := f x = y ∧ p x
def block (f : X → Y) (y : Y) (x : X) := f x = y
def wieviel (f : X → Y) (p : X → Prop) (y : Y) := zahl (fach f p y)
def kap (f : X → Y) (y : Y) := zahl (block f y)

omit [Raum Y] in
theorem sumFachListe (f : X → Y) (p : X → Prop) (l : List Y) (h : l.Nodup) :
    (l.map (wieviel f p)).sum = zahl (fun x => f x ∈ l ∧ p x) := by
  induction l with
  | nil => exact (leer (fun x (g : f x ∈ [] ∧ p x) => List.not_mem_nil g.1)).symm
  | cons y l ih =>
    obtain ⟨b,t⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.sum_cons,ih t,wieviel]
    rw [← trennung (fach f p y) _ (fun x a e => b (a.1 ▸ e.1))]
    apply extZ
    intro x
    simp only [fach,List.mem_cons]
    exact ⟨fun g => g.elim (fun a => ⟨.inl a.1,a.2⟩) (fun a => ⟨.inr a.1,a.2⟩),
      fun g => g.1.elim (fun a => .inl ⟨a,g.2⟩) (fun a => .inr ⟨a,g.2⟩)⟩

theorem sumFach (f : X → Y) (p : X → Prop) : summe (wieviel f p) = zahl p := by
  unfold summe
  rw [sumFachListe f p _ (alleNd Y)]
  exact extZ (fun x => and_iff_right (inAlle (f x)))

theorem sumBlock (f : X → Y) : summe (kap f) = anzahl X := by
  have e : kap f = wieviel f (fun _ => True) :=
    funext (fun y => extZ (fun x => (and_iff_left trivial).symm))
  rw [e]
  exact sumFach f _

theorem sumOben {f : X → Y} {k : Nat} (h : ∀ y, k ≤ kap f y) :
    anzahl Y * k ≤ anzahl X := by
  rw [← sumBlock f,← sumFest]
  exact sumMono h

theorem sumVergleich {f : X → Y} {p : X → Prop} {g : Y → Nat}
    (h : ∀ y, g y ≤ wieviel f p y) : summe g ≤ zahl p := by
  rw [← sumFach f p]
  exact sumMono h

theorem surjKlein {f : X → Y} (s : ∀ y, ∃ x, f x = y) : anzahl Y ≤ anzahl X := by
  apply bildLe f
  intro y _
  obtain ⟨x,e⟩ := s y
  exact ⟨x,trivial,e⟩

theorem echtKlein {f : X → Y} (s : ∀ y, ∃ x, f x = y) {x y : X}
    (e : f x = f y) (d : x ≠ y) : anzahl Y < anzahl X := by
  apply Nat.lt_of_not_ge
  intro b
  apply d
  apply surjInj f (p:=fun _ => True) (q:=fun _ => True) _ b x y trivial trivial e
  intro z _
  obtain ⟨w,h⟩ := s z
  exact ⟨w,trivial,h⟩

end
end Lift
