import KongRueck

/- Besuche während eines kürzesten projizierten Wortes. -/
namespace Lift.Ordnung.Wahl
open Classical
noncomputable section
variable {Q A C : Type} {d : DFA Q A} {p : Q → C}
  {O : Ordnung d p} {D : O.Wahl} {c : C} {w : List A}

structure Spur (D : O.Wahl) (c : C) (w : List A) where
  start : Q
  min : O.Mins c start
  ziel : Vereinigt D.proj (O.Mins c) w
  klein : ∀ v, Vereinigt D.proj (O.Mins c) v → w.length ≤ v.length

theorem restStueck (d : DFA Q A) (w : List A) {i j : Nat} (h : i ≤ j) (x : Q) :
    lauf d (w.drop i) x = lauf d (w.drop j) (lauf d (stueck w i j) x) := by
  have e := List.take_append_drop (j-i) (w.drop i)
  rw [List.drop_drop,Nat.add_sub_of_le h] at e
  exact (congrArg (fun v => lauf d v x) e).symm.trans (anhang d _ _ _)

namespace Spur
variable (S : Spur D c w)

def ort (i : Fin w.length) := p (besuch D.proj w i.val S.start)
def trifft (D : O.Wahl) (c : C) (w : List A) (i : Fin w.length) (y : Q) :=
  ∃ x, O.Mins c x ∧ besuch D.proj w i.val x = y

theorem drin (b : BlockStabil d p) (i : Fin w.length) (y : Q) (h : trifft D c w i y) :
    O.Mins (S.ort i) y := by
  obtain ⟨x,g,rfl⟩ := h
  exact ⟨blockLauf (D.stabil b) _ (g.1.trans S.min.1.symm),D.untenBleibt _ g.2⟩

theorem mindestens [Raum Q] (S : Spur D c w) (i : Fin w.length) :
    2 ≤ zahl (trifft D c w i) := by
  let z := besuch D.proj w i.val S.start
  have e : trifft D c w i z := ⟨S.start,S.min,rfl⟩
  apply Nat.le_of_not_gt
  intro l
  have u : Vereinigt D.proj (O.Mins c) (w.take i.val) := by
    refine ⟨z,?_⟩
    intro x h
    have t : trifft D c w i (lauf D.proj (w.take i.val) x) := ⟨x,h,rfl⟩
    exact byContradiction (fun q => Nat.not_le_of_lt l (zwei t e q))
  exact Nat.not_le_of_lt (kurz w i.isLt) (S.klein _ u)

theorem ohneWiederholung (S : Spur D c w) {i j : Fin w.length} (l : i.val < j.val)
    (h : ∀ y, trifft D c w i y → trifft D c w j y) : False := by
  apply Nat.not_le_of_lt (schneide w l (Nat.le_of_lt j.isLt))
  apply S.klein
  obtain ⟨z,g⟩ := S.ziel
  refine ⟨z,?_⟩
  intro x e
  obtain ⟨y,hy,q⟩ := h _ ⟨x,e,rfl⟩
  rw [anhang]
  change lauf D.proj _ (besuch D.proj w i.val x) = z
  rw [← q,nachRest,g y hy]

theorem ohneSprung (S : Spur D c w) {i j k : Fin w.length}
    (l : i.val < j.val) (r : j.val < k.val)
    (h : ∀ y, trifft D c w i y →
      trifft D c w k (lauf D.proj (stueck w j.val k.val) y)) : False := by
  apply Nat.not_le_of_lt (schneide w l (Nat.le_of_lt j.isLt))
  apply S.klein
  obtain ⟨z,g⟩ := S.ziel
  refine ⟨z,?_⟩
  intro x e
  obtain ⟨y,hy,q⟩ := h _ ⟨x,e,rfl⟩
  rw [anhang,restStueck D.proj w (Nat.le_of_lt r)]
  change lauf D.proj _ (lauf D.proj _ (besuch D.proj w i.val x)) = z
  rw [← q,nachRest,g y hy]

theorem keinZweiter [Raum Q] (b : BlockStabil d p) {t : C} (klein : O.m t ≤ 2)
    {i j : Fin w.length} (hi : S.ort i = t) (hj : S.ort j = t) (l : i.val < j.val) :
    False := by
  have ei : ∀ y, trifft D c w i y → O.Mins t y := hi ▸ S.drin b i
  have ej : ∀ y, trifft D c w j y → O.Mins t y := hj ▸ S.drin b j
  have vollJ : zahl (O.Mins t) ≤ zahl (trifft D c w j) :=
    Nat.le_trans klein (S.mindestens j)
  exact S.ohneWiederholung l (fun y e => voll ej vollJ (ei y e))

theorem keinDritter [Raum Q] (b : BlockStabil d p) (treu : D.TreuDrei)
    {t : C} (drei : O.m t = 3)
    {i j k : Fin w.length} (hi : S.ort i = t) (hj : S.ort j = t) (hk : S.ort k = t)
    (l : i.val < j.val) (r : j.val < k.val) : False := by
  let v := stueck w j.val k.val
  let H (u : Q) := ∃ y, O.Mins t y ∧ lauf D.proj v y = u
  have inF : ∀ y, trifft D c w i y → O.Mins t y := hi ▸ S.drin b i
  have inJ : ∀ y, trifft D c w j y → O.Mins t y := hj ▸ S.drin b j
  have inH : ∀ y, trifft D c w k y → H y := by
    rintro y ⟨x,h,rfl⟩
    exact ⟨_,inJ _ ⟨x,h,rfl⟩,nachStueck _ _ (Nat.le_of_lt r) _⟩
  have inT : ∀ y, H y → O.Mins t y := by
    rintro y ⟨x,h,rfl⟩
    refine ⟨?_,D.untenBleibt v h.2⟩
    have q := blockLauf (D.stabil b) v (x:=x) (y:=besuch D.proj w j.val S.start)
      (h.1.trans hj.symm)
    unfold v at q
    rw [nachStueck _ _ (Nat.le_of_lt r)] at q
    exact q.trans hk
  by_cases f : ∀ y, O.Mins t y → H y
  · have e := treu t drei v f
    apply S.ohneWiederholung r
    intro y hy
    obtain ⟨x,h,q⟩ := hy
    have g := e _ (inJ y ⟨x,h,q⟩)
    rw [← q] at g
    unfold v at g
    rw [nachStueck _ _ (Nat.le_of_lt r)] at g
    exact ⟨x,h,g.trans q⟩
  · have u : zahl H < O.m t := by
      apply Nat.lt_of_not_ge
      intro z
      exact f (fun _ q => voll inT z q)
    have z := S.mindestens k
    have a : zahl H ≤ zahl (trifft D c w k) := by omega
    apply S.ohneSprung l r
    intro y hy
    exact voll inH a ⟨y,inF y hy,rfl⟩

end Spur
end
end Lift.Ordnung.Wahl
