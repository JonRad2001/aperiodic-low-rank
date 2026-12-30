import KongTeilung

/- Additive Reduktion der Längenfrage B2 auf einen Quotienten.
   Das Alphabet kann beliebig sein. Die Aperiodizität wird für jedes
   Wort mit eigenem Exponenten vorausgesetzt. -/
namespace Lift
open Classical
noncomputable section

theorem stufe {A : Type} (k : Nat) :
    ∀ {Q C : Type} [Raum Q] [Raum C] {d : DFA Q A} {p : Q → C},
      anzahl Q - anzahl C = k →
      Stark d → Aper d → BlockStabil d p → Surj p → Klein p → ∀ c, Ziel d p c := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro Q C _ _ d p e s a b u h c
    by_cases g : Atom d p
    · exact atomSchritt s a b u h g c
    obtain ⟨T,ft,j,l,v,q,m,bj,bl,f,r⟩ := zwischen u b g
    obtain ⟨hj,hl⟩ := vererbt u v m h
    have low : anzahl Q - anzahl T < k := by omega
    have high : anzahl T - anzahl C < k := by omega
    exact kombiniere v m bj (ih _ low rfl s a bj v hj)
      (ih _ high rfl (faktorStark v bj s) (faktorAper v bj a) bl q hl c)

variable {Q A C : Type} {d : DFA Q A} {p : Q → C} [Raum Q] [Raum C]

theorem klasse (s : Stark d) (a : Aper d) (b : BlockStabil d p) (u : Surj p)
    (h : (∃ t, kap p t ≤ 3) ∨ ∀ t, kap p t ≤ 5) (c : C) :
    ∃ w, w.length + anzahl C ≤ anzahl Q ∧ ∃ x, ∀ y, p y = c → lauf d w y = x :=
  stufe _ rfl s a b u h c

def Reset (d : DFA Q A) (w : List A) := ∃ x, ∀ y, lauf d w y = x
def B2 (d : DFA Q A) [Raum Q] := ∃ w, w.length ≤ anzahl Q - 1 ∧ Reset d w

theorem ergaenze (s : Stark d) (a : Aper d) (b : BlockStabil d p) (u : Surj p)
    (h : Klein p) {v : List A} (r : Reset (faktor d p u) v) :
    ∃ w, w.length + anzahl C ≤ anzahl Q ∧ Reset d (v++w) := by
  obtain ⟨c,e⟩ := r
  obtain ⟨w,z,x,f⟩ := klasse s a b u h c
  refine ⟨w,z,x,?_⟩
  intro y
  rw [anhang]
  exact f _ ((faktorLauf u b v y).symm.trans (e (p y)))

theorem vererbung (s : Stark d) (a : Aper d) (b : BlockStabil d p) (u : Surj p)
    (h : Klein p) (g : B2 (faktor d p u)) : B2 d := by
  obtain ⟨v,q,r⟩ := g
  have n : 1 ≤ anzahl C := by
    obtain ⟨c,_⟩ := r
    exact pos (p:=fun _ : C => True) (x:=c) trivial
  obtain ⟨w,z,f⟩ := ergaenze s a b u h r
  exact ⟨v++w,by rw [List.length_append]; omega,f⟩

/-- Ketten enden bei einem Einzustandsautomaten. Jede Stufe löst eine
    Kongruenz der genannten Art auf. Die Stufenzahl ist unbeschränkt. -/
inductive Kette {A : Type} : {Q : Type} → [Raum Q] → DFA Q A → Prop
  | null {Q : Type} [Raum Q] (d : DFA Q A) (x : Q) (h : ∀ y, y = x) : Kette d
  | schritt {Q C : Type} [Raum Q] [Raum C] {d : DFA Q A} {p : Q → C}
      (b : BlockStabil d p) (u : Surj p) (h : Klein p) (r : Kette (faktor d p u)) :
      Kette d

theorem kette (s : Stark d) (a : Aper d) (g : Kette d) : B2 d := by
  induction g with
  | null _ x h => exact ⟨[],Nat.zero_le _,x,h⟩
  | schritt b u h _ ih =>
    exact vererbung s a b u h (ih (faktorStark u b s) (faktorAper u b a))

theorem endlich {n k c : Nat} (d : Fin n → Fin k → Fin n) (p : Fin n → Fin c)
    (s : ∀ x y, ∃ w : List (Fin k), w.foldl d x = y)
    (a : ∀ w : List (Fin k), ∃ i, it (w.foldl d) i = it (w.foldl d) (i+1))
    (b : ∀ x y r, p x = p y → p (d x r) = p (d y r))
    (u : ∀ t, ∃ x, p x = t)
    (h : (∃ t, zahl (fun x => p x = t) ≤ 3) ∨ ∀ t, zahl (fun x => p x = t) ≤ 5)
    (t : Fin c) : ∃ w : List (Fin k), w.length + c ≤ n ∧
        ∃ x, ∀ y, p y = t → w.foldl d y = x := by
  obtain ⟨w,l,z⟩ := klasse (d:=d) (p:=p) s a b u h t
  rw [finAnzahl,finAnzahl] at l
  exact ⟨w,l,z⟩

end
end Lift
