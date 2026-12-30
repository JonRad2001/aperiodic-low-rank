import KongBesuch

namespace Lift
open Classical
noncomputable section
variable {Q A C : Type} {d : DFA Q A} {p : Q → C} [Raum Q] [Raum C]

def Ziel (d : DFA Q A) (p : Q → C) (c : C) :=
  ∃ w, w.length + anzahl C ≤ anzahl Q ∧ Vereinigt d (block p c) w

namespace Ordnung
variable {O : Ordnung d p}

theorem Wahl.Spur.laenge {D : O.Wahl} {c : C} {w : List A} (S : Wahl.Spur D c w)
    (b : BlockStabil d p) (treu : D.TreuDrei)
    (k : ∀ t, 2 ≤ O.m t) (u : ∀ t, O.m t ≤ 3) :
    w.length + anzahl C ≤ zahl O.Min := by
  have v : ∀ t, kap S.ort t + 1 ≤ O.m t := by
    intro t
    have lo := k t
    have hi := u t
    by_cases q : O.m t ≤ 2
    · have h : ¬2 ≤ kap S.ort t := by
        intro z
        obtain ⟨i,j,e,f,l⟩ := zweiZeiten z
        exact S.keinZweiter b q e f l
      omega
    · have h : ¬3 ≤ kap S.ort t := by
        intro z
        obtain ⟨i,j,r,e,f,g,l,a⟩ := dreiZeiten z
        exact S.keinDritter b treu (by omega : O.m t = 3) e f g l a
      omega
  have r : summe (fun t => kap S.ort t + 1) ≤ zahl O.Min := sumVergleich v
  rwa [sumAdd,sumFest,Nat.mul_one,sumBlock,finAnzahl] at r

variable (O : Ordnung d p)

theorem fertig (s : Stark d) {c : C} {w : List A} {z : Q}
    (l : w.length + anzahl C ≤ zahl (dual O).Min)
    (g : ∀ x, p x = c → O.le z (lauf d w x)) : Ziel d p c := by
  obtain ⟨u,_,h⟩ := (dual O).unten z
  obtain ⟨v,q,r⟩ := weg s (r:=(dual O).Min) ⟨u,h⟩ z
  refine ⟨w++v,by rw [List.length_append]; omega,lauf d v z,?_⟩
  intro x e
  rw [anhang]
  exact (r _ (O.transport v (g x e))).symm

theorem projektion (s : Stark d) (a : Aper d) (b : BlockStabil d p) (u : Surj p)
    (D : O.Wahl) (treu : D.TreuDrei)
    (k : ∀ t, 2 ≤ O.m t) (h : ∀ t, O.m t ≤ 3)
    (g : zahl O.Min ≤ zahl (dual O).Min) (c : C) : Ziel d p c := by
  obtain ⟨w,r,f⟩ := kleinste List.length (D.moeglich a s u c)
  obtain ⟨x,hx⟩ := O.existiert u c
  let S : Wahl.Spur D c w := ⟨x,hx,r,f⟩
  obtain ⟨z,e⟩ := D.schranke r
  exact O.fertig s (Nat.le_trans (S.laenge b treu k h) g) e

theorem endpunkt (s : Stark d) (b : BlockStabil d p) (u : Surj p)
    (e : ∃ t, O.Eins t) (h : zahl (dual O).Eins ≤ zahl O.Eins) (c : C) :
    Ziel d p c := by
  obtain ⟨x,hx⟩ := u c
  obtain ⟨w,j,l⟩ := blockWeg s u b e c
  obtain ⟨y,_,f⟩ := O.einziges u (l x hx)
  have r := (dual O).mindViele u
  apply O.fertig s (w:=w) (z:=y) (by omega)
  intro z hz
  exact f _ (blockLauf b w (hz.trans hx.symm))

theorem endpunktBeide (s : Stark d) (b : BlockStabil d p) (u : Surj p)
    (e : (∃ t, O.Eins t) ∨ ∃ t, (dual O).Eins t) (c : C) : Ziel d p c := by
  have q : 0 < zahl O.Eins ∨ 0 < zahl (dual O).Eins := by
    rcases e with ⟨t,h⟩|⟨t,h⟩
    · exact .inl (pos h)
    · exact .inr (pos h)
  by_cases f : zahl (dual O).Eins ≤ zahl O.Eins
  · exact O.endpunkt s b u (ziele (by omega)) f c
  · exact (dual O).endpunkt s b u (ziele (by omega))
      (show zahl O.Eins ≤ zahl (dual O).Eins by omega) c

theorem fuenf (s : Stark d) (a : Aper d) (b : BlockStabil d p) (u : Surj p)
    (z : ∀ c, 2 ≤ kap p c) (k : ∀ t, 2 ≤ O.m t) (j : ∀ t, 2 ≤ (dual O).m t)
    (h : ∀ t, kap p t ≤ 5) (g : zahl O.Min ≤ zahl (dual O).Min) (c : C) :
    Ziel d p c := by
  have hi : ∀ t, O.m t ≤ 3 := by
    intro t
    have r := O.sumMin z t
    have v := j t
    have y := h t
    omega
  have eben : ∀ t, O.m t = 3 → ∀ x, p x = t → O.Min x ∨ (dual O).Min x := by
    intro t e x hx
    have v := j t
    have y := h t
    exact O.zweiEbenen z (c:=t) (by omega) hx
  obtain ⟨D⟩ := O.wahlEx u
  exact O.projektion s a b u D (D.rueckkehr a b hi eben) k hi g c

end Ordnung

def Klein (p : Q → C) := (∃ t, kap p t ≤ 3) ∨ ∀ t, kap p t ≤ 5

theorem geordnet (O : Ordnung d p) (s : Stark d) (a : Aper d) (b : BlockStabil d p)
    (u : Surj p) (z : ∀ c, 2 ≤ kap p c) (h : Klein p) (c : C) : Ziel d p c := by
  by_cases e : (∃ t, O.Eins t) ∨ ∃ t, (dual O).Eins t
  · exact O.endpunktBeide s b u e c
  have l := O.minZwei u (fun t q => e (.inl ⟨t,q⟩))
  have r := (dual O).minZwei u (fun t q => e (.inr ⟨t,q⟩))
  rcases h with ⟨t,f⟩|h
  · have m := O.sumMin z t
    have v := l t
    have y := r t
    omega
  · by_cases g : zahl O.Min ≤ zahl (dual O).Min
    · exact O.fuenf s a b u z l r h g c
    · exact (dual O).fuenf s a b u z r l h
        (show zahl (dual O).Min ≤ zahl O.Min by omega) c

end
end Lift
