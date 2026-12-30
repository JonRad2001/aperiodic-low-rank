import KongOrdnung

namespace Lift
open Classical
noncomputable section
variable {Q A C : Type} {d : DFA Q A} {p : Q → C}

namespace Ordnung
variable (O : Ordnung d p)
def Min (x : Q) := ∀ y, O.le y x → x = y
def Mins (c : C) := fach p O.Min c
def m [Raum Q] := wieviel p O.Min
def Eins [Raum Q] (c : C) := O.m c = 1

theorem transport (w : List A) {x y : Q} (h : O.le x y) :
    O.le (lauf d w x) (lauf d w y) := stabLauf O.stab w h

variable [Raum Q]
theorem unten (x : Q) : ∃ y, O.le y x ∧ O.Min y := by
  let pred (z : Q) (t : Q) := O.le t z
  have e : ∃ y, O.le y x := ⟨x,O.refl _⟩
  obtain ⟨y,h,g⟩ := kleinste (fun z => zahl (pred z)) e
  refine ⟨y,h,?_⟩
  intro t r
  apply byContradiction
  intro b
  have l : zahl (pred t) < zahl (pred y) :=
    streng (p:=pred t) (q:=pred y) (fun u c => O.trans u t y c r)
      (O.refl y) (fun a => b (O.anti y t a r))
  exact Nat.not_lt_of_le (g t (O.trans _ _ _ r h)) l

theorem existiert (s : Surj p) (c : C) : ∃ x, O.Mins c x := by
  obtain ⟨z,rfl⟩ := s c
  obtain ⟨x,l,h⟩ := O.unten z
  exact ⟨x,O.innen x z l,h⟩

theorem mindEins (s : Surj p) (c : C) : 1 ≤ O.m c := by
  obtain ⟨x,h⟩ := O.existiert s c
  exact pos h

theorem einziges {c : C} (s : Surj p) (e : O.Eins c) :
    ∃ x, O.Mins c x ∧ ∀ z, p z = c → O.le x z := by
  obtain ⟨x,h⟩ := O.existiert s c
  refine ⟨x,h,?_⟩
  intro z hz
  obtain ⟨y,b,k⟩ := O.unten z
  have g : O.Mins c y := ⟨(O.innen _ _ b).trans hz,k⟩
  by_cases q : x = y
  · exact q.symm ▸ b
  have l : 2 ≤ O.m c := zwei h g q
  unfold Eins at e
  omega

theorem minZwei (s : Surj p) (h : ∀ c, ¬O.Eins c) (c : C) : 2 ≤ O.m c := by
  have b := h c
  unfold Eins at b
  have z := O.mindEins s c
  omega

omit [Raum Q] in
theorem senkrecht {x : Q} (l : O.Min x) (u : (dual O).Min x)
    {z : Q} (b : p z = p x) : z = x := by
  have t : ∀ i j, O.le i j → (i = x ↔ j = x) := by
    intro i j e
    constructor
    · rintro rfl
      exact (u _ e).symm
    · rintro rfl
      exact (l _ e).symm
  exact O.zus (fun y => y = x) t x z b.symm rfl

theorem getrenntMin (z : ∀ c, 2 ≤ kap p c) (x : Q) (h : O.Min x) :
    ¬ (dual O).Min x := by
  intro u
  have e : kap p (p x) = 1 :=
    einzig (p:=block p (p x)) (x:=x) rfl (fun _ q => O.senkrecht h u q)
  have f := z (p x)
  omega

theorem sumMin (z : ∀ c, 2 ≤ kap p c) (c : C) :
    O.m c + (dual O).m c ≤ kap p c :=
  disjLe (p:=O.Mins c) (q:=(dual O).Mins c) (r:=block p c)
    (fun x a b => O.getrenntMin z x a.2 b.2) (fun _ t => t.1) (fun _ t => t.1)

theorem zweiEbenen (z : ∀ c, 2 ≤ kap p c) {c : C}
    (b : kap p c ≤ O.m c + (dual O).m c) {x : Q} (e : p x = c) :
    O.Min x ∨ (dual O).Min x := by
  have h := disjVoll (p:=O.Mins c) (q:=(dual O).Mins c) (r:=block p c)
    (fun x a b => O.getrenntMin z x a.2 b.2) (fun _ t => t.1) (fun _ t => t.1)
    b (x:=x) e
  exact h.imp And.right And.right

theorem nachbar {c : C} {x : Q} (h : O.Mins c x) (z : 2 ≤ O.m c) :
    ∃ y u, O.Mins c y ∧ y ≠ x ∧ O.le x u ∧ O.le y u := by
  apply byContradiction
  intro fehl
  have r : ∀ i j, O.le i j → (O.le x i ↔ O.le x j) := by
    intro i j b
    refine ⟨fun q => O.trans x i j q b,?_⟩
    intro q
    obtain ⟨y,t,l⟩ := O.unten i
    have e : p y = c :=
      ((O.innen _ _ t).trans (O.innen _ _ b)).trans ((O.innen _ _ q).symm.trans h.1)
    have a : y = x := byContradiction (fun u =>
      fehl ⟨y,j,⟨e,l⟩,u,q,O.trans _ _ _ t b⟩)
    exact a ▸ t
  obtain ⟨y,g,b⟩ := verschieden h z
  have e := O.zus (O.le x) r x y (h.1.trans g.1.symm) (O.refl x)
  exact b (g.2 _ e)

theorem mindViele [Raum C] (s : Surj p) :
    anzahl C * 2 ≤ zahl O.Min + zahl O.Eins := by
  have l : summe (fun _ : C => 2) ≤ summe (fun c => O.m c + wert O.Eins c) := by
    apply sumMono
    intro c
    have z := O.mindEins s c
    unfold wert Eins
    split <;> omega
  rw [sumFest,sumAdd,sumWert] at l
  have q : summe O.m = zahl O.Min := sumFach p O.Min
  rwa [q] at l

end Ordnung
end
end Lift
