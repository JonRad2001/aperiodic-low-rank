import KongSumme

namespace Lift
open Classical
noncomputable section

abbrev DFA (Q A : Type) := Q → A → Q
variable {Q A C : Type}

def lauf (d : DFA Q A) (w : List A) (x : Q) := w.foldl d x

def it (u : Q → Q) : Nat → Q → Q
  | 0,x => x
  | i+1,x => u (it u i x)

def wieder (w : List A) : Nat → List A
  | 0 => []
  | i+1 => wieder w i ++ w

def Stark (d : DFA Q A) := ∀ x y, ∃ w, lauf d w x = y
def Aper (d : DFA Q A) := ∀ w, ∃ i, it (lauf d w) i = it (lauf d w) (i+1)
def Stabil (d : DFA Q A) (r : Q → Q → Prop) :=
  ∀ x y a, r x y → r (d x a) (d y a)
def BlockStabil (d : DFA Q A) (p : Q → C) := Stabil d (fun x y => p x = p y)
def Surj (p : Q → C) := ∀ c, ∃ x, p x = c
def Vereinigt (d : DFA Q A) (p : Q → Prop) (w : List A) :=
  ∃ x, ∀ y, p y → lauf d w y = x

variable {d : DFA Q A} {p : Q → C}

theorem anhang (d : DFA Q A) (u v : List A) (x : Q) :
    lauf d (u ++ v) x = lauf d v (lauf d u x) := by simp [lauf]

theorem itLauf (d : DFA Q A) (w : List A) (i : Nat) (x : Q) :
    lauf d (wieder w i) x = it (lauf d w) i x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [wieder,anhang,ih,it]

theorem itSchritt (f : Q → Q) (i : Nat) (x : Q) :
    it f i (f x) = it f (i+1) x := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg f ih

theorem stabLauf {r : Q → Q → Prop} (h : Stabil d r) (w : List A) {x y : Q}
    (b : r x y) : r (lauf d w x) (lauf d w y) := by
  induction w generalizing x y with
  | nil => exact b
  | cons a w ih => exact ih (h _ _ a b)

theorem blockLauf (h : BlockStabil d p) (w : List A) {x y : Q} (b : p x = p y) :
    p (lauf d w x) = p (lauf d w y) := stabLauf h w b

theorem fixiert (a : Aper d) (w : List A) (S : Q → Prop)
    (s : ∀ y, S y → ∃ x, S x ∧ lauf d w x = y) (x : Q) (h : S x) :
    lauf d w x = x := by
  obtain ⟨i,e⟩ := a w
  have v : ∀ j y, S y → ∃ z, it (lauf d w) j z = y := by
    intro j
    induction j with
    | zero => exact fun y _ => ⟨y,rfl⟩
    | succ j ih =>
      intro y hy
      obtain ⟨z,hz,rfl⟩ := s y hy
      obtain ⟨t,rfl⟩ := ih z hz
      exact ⟨t,rfl⟩
  obtain ⟨z,rfl⟩ := v i x h
  exact (congrFun e z).symm

theorem paar (a : Aper d) (s : Stark d) (x y : Q) :
    ∃ w, lauf d w x = lauf d w y := by
  obtain ⟨u,rfl⟩ := s x y
  obtain ⟨i,e⟩ := a u
  exact ⟨wieder u i,by rw [itLauf,itLauf,itSchritt]; exact congrFun e x⟩

theorem vereinigeListe (a : Aper d) (s : Stark d) (x : Q) (l : List Q) :
    ∃ w, ∀ y ∈ l, lauf d w y = lauf d w x := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons y l ih =>
    obtain ⟨u,h⟩ := ih
    obtain ⟨v,e⟩ := paar a s (lauf d u y) (lauf d u x)
    refine ⟨u++v,?_⟩
    intro z hz
    rw [anhang,anhang]
    rcases List.mem_cons.mp hz with rfl|b
    · exact e
    · rw [h z b]

theorem resetNach [Raum Q] (a : Aper d) (s : Stark d) (x : Q) :
    ∃ w, ∀ y, lauf d w y = x := by
  obtain ⟨u,h⟩ := vereinigeListe a s x (alle Q)
  obtain ⟨v,e⟩ := s (lauf d u x) x
  exact ⟨u++v,fun y => by rw [anhang,h y (inAlle y),e]⟩

def faktor (d : DFA Q A) (p : Q → C) (s : Surj p) : DFA C A :=
  fun c a => p (d (choose (s c)) a)

theorem faktorSchritt (s : Surj p) (b : BlockStabil d p) (x : Q) (a : A) :
    faktor d p s (p x) a = p (d x a) := b _ x a (choose_spec (s (p x)))

theorem faktorLauf (s : Surj p) (b : BlockStabil d p) (w : List A) (x : Q) :
    lauf (faktor d p s) w (p x) = p (lauf d w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change lauf (faktor d p s) w (faktor d p s (p x) a) = _
    rw [faktorSchritt s b,ih]
    rfl

theorem faktorStark (s : Surj p) (b : BlockStabil d p) (h : Stark d) :
    Stark (faktor d p s) := by
  intro c e
  obtain ⟨x,rfl⟩ := s c
  obtain ⟨y,rfl⟩ := s e
  obtain ⟨w,rfl⟩ := h x y
  exact ⟨w,faktorLauf s b w x⟩

theorem faktorAper (s : Surj p) (b : BlockStabil d p) (h : Aper d) :
    Aper (faktor d p s) := by
  intro w
  obtain ⟨i,e⟩ := h w
  refine ⟨i,?_⟩
  funext c
  obtain ⟨x,rfl⟩ := s c
  rw [← itLauf,← itLauf,faktorLauf s b,faktorLauf s b,itLauf,itLauf]
  exact congrArg p (congrFun e x)

end
end Lift
