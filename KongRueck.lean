import KongWahl

/- Voller Rang auf den Minima einer größten Faser bedeutet in zwei
   Ebenen echte Wirkung des Wortes. Für die spätere Zählung genügt k=3. -/
namespace Lift.Ordnung.Wahl
open Classical
noncomputable section
variable {Q A C : Type} {d : DFA Q A} {p : Q → C}
  {O : Ordnung d p} (D : O.Wahl)

theorem laufEcht [Raum Q] (b : BlockStabil d p) {k : Nat} (z : 2 ≤ k)
    (gross : ∀ c, O.m c ≤ k)
    (eben : ∀ c, O.m c = k → ∀ x, p x = c → O.Min x ∨ (dual O).Min x)
    (w : List A) {c : C} (h : O.m c = k) (j : InjAuf (O.Mins c) (lauf D.proj w))
    {x : Q} (hx : O.Mins c x) : lauf D.proj w x = lauf d w x := by
  induction w generalizing c x with
  | nil => rfl
  | cons a w ih =>
    let f (y : Q) := D.proj y a
    let u := p (f x)
    have inj : InjAuf (O.Mins c) f :=
      fun i l hi hl e => j i l hi hl (congrArg (lauf D.proj w) e)
    have nach : ∀ i, O.Mins c i → O.Mins u (f i) := by
      intro i g
      exact ⟨D.stabil b i x a (g.1.trans hx.1.symm),D.min i a⟩
    have le : O.m c ≤ O.m u := injLe f nach inj
    have gu := gross u
    have eu : O.m u = k := by omega
    have sx : p (d x a) = u := (D.gleicherBlock x a).symm
    have t : f x = d x a := D.echt (c:=c) (by omega) inj hx (eben u eu _ sx)
    have voll : ∀ y, O.Mins u y → ∃ i, O.Mins c i ∧ f i = y :=
      injVoll f nach inj (show O.m u ≤ O.m c by omega)
    have rest : InjAuf (O.Mins u) (lauf D.proj w) := by
      intro i l hi hl e
      obtain ⟨y,hy,rfl⟩ := voll i hi
      obtain ⟨v,hv,rfl⟩ := voll l hl
      exact congrArg f (j y v hy hv e)
    change lauf D.proj w (f x) = lauf d w (d x a)
    rw [ih eu rest (nach x hx),t]

def TreuDrei [Raum Q] := ∀ c, O.m c = 3 → ∀ w,
    (∀ y, O.Mins c y → ∃ x, O.Mins c x ∧ lauf D.proj w x = y) →
    ∀ x, O.Mins c x → lauf D.proj w x = x

theorem rueckkehr [Raum Q] (a : Aper d) (b : BlockStabil d p)
    (gross : ∀ c, O.m c ≤ 3)
    (eben : ∀ c, O.m c = 3 → ∀ x, p x = c → O.Min x ∨ (dual O).Min x) :
    D.TreuDrei := by
  intro c h w r x hx
  have j : InjAuf (O.Mins c) (lauf D.proj w) := surjInj _ r (Nat.le_refl _)
  have f : ∀ y, O.Mins c y → lauf D.proj w y = lauf d w y :=
    fun _ e => D.laufEcht b (by decide : 2 ≤ 3) gross eben w h j e
  rw [f x hx]
  apply fixiert a w (O.Mins c) _ x hx
  intro y hy
  obtain ⟨v,hv,e⟩ := r y hy
  exact ⟨v,hv,(f v hv).symm.trans e⟩

end
end Lift.Ordnung.Wahl
