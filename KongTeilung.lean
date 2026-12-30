import KongSchranke

namespace Lift
open Classical
noncomputable section
variable {Q A C T : Type} {d : DFA Q A} {p : Q → C}

theorem platz [Raum Q] (u : Surj p) (c : C) : 1 ≤ kap p c := by
  obtain ⟨x,h⟩ := u c
  exact pos (p:=block p c) (x:=x) h

theorem einzel [Raum Q] [Raum C] (s : Stark d) (b : BlockStabil d p) (u : Surj p)
    (e : ∃ t, kap p t ≤ 1) (c : C) : Ziel d p c := by
  let r (t : C) := kap p t ≤ 1
  obtain ⟨w,h,f⟩ := blockWeg s u b (r:=r) e c
  have g : summe (fun _ : C => 2) ≤ summe (fun t => kap p t + wert r t) := by
    apply sumMono
    intro t
    have l := platz u t
    unfold wert r
    split <;> omega
  rw [sumFest,sumAdd,sumBlock,sumWert] at g
  obtain ⟨x,hx⟩ := u c
  refine ⟨w,by omega,lauf d w x,?_⟩
  intro y hy
  have a : kap p (p (lauf d w x)) ≤ 1 := f x hx
  have e1 : block p (p (lauf d w x)) (lauf d w x) := rfl
  have e2 : block p (p (lauf d w x)) (lauf d w y) :=
    blockLauf b w (Eq.trans hy hx.symm)
  exact byContradiction (fun q => Nat.not_le_of_lt (Nat.lt_succ_of_le a) (zwei e2 e1 q))

theorem atomSchritt [Raum Q] [Raum C] (s : Stark d) (a : Aper d) (b : BlockStabil d p)
    (u : Surj p) (k : Klein p) (atom : Atom d p) (c : C) : Ziel d p c := by
  by_cases e : ∃ t, kap p t ≤ 1
  · exact einzel s b u e c
  have z : ∀ t, 2 ≤ kap p t := by
    intro t
    have h : ¬ kap p t ≤ 1 := fun q => e ⟨t,q⟩
    omega
  obtain ⟨x,hx⟩ := u c
  obtain ⟨y,hy,ne⟩ := verschieden (p:=block p c) (x:=x) hx (z c)
  have ex : ∃ v, getrennt p v := ⟨(y,x),Eq.trans hy hx.symm,ne⟩
  obtain ⟨O⟩ := ordnungEx a b atom ex
  exact geordnet O s a b u z k c

theorem teilung (g : ¬Atom d p) :
    ∃ r, Verfeinert d p r ∧ (∃ x y, r x y ∧ x ≠ y) ∧ (∃ x y, p x = p y ∧ ¬r x y) := by
  apply byContradiction
  intro h
  apply g
  intro r v t x y b
  exact byContradiction (fun e => h ⟨r,v,t,x,y,b,e⟩)

theorem vererbt [Raum Q] [Raum T] {j : Q → T} {l : T → C}
    (u : Surj p) (v : Surj j) (e : ∀ x, l (j x) = p x)
    (k : Klein p) : Klein j ∧ Klein l := by
  have a : ∀ t, kap j t ≤ kap p (l t) := by
    intro t
    apply mono
    intro x h
    exact (e x).symm.trans (congrArg l h)
  have b : ∀ c, kap l c ≤ kap p c := by
    intro c
    apply bildLe j
    intro t h
    obtain ⟨x,rfl⟩ := v t
    exact ⟨x,(e x).symm.trans h,rfl⟩
  rcases k with ⟨c,h⟩|k
  · obtain ⟨x,rfl⟩ := u c
    have g := a (j x)
    rw [e] at g
    exact ⟨.inl ⟨j x,Nat.le_trans g h⟩,.inl ⟨p x,Nat.le_trans (b _) h⟩⟩
  · exact ⟨.inr (fun t => Nat.le_trans (a t) (k _)),.inr (fun t => Nat.le_trans (b t) (k _))⟩

theorem kombiniere [Raum Q] [Raum T] [Raum C] {j : Q → T} {l : T → C}
    (v : Surj j) (e : ∀ x, l (j x) = p x) (b : BlockStabil d j)
    (unten : ∀ t, Ziel d j t) {c : C} (oben : Ziel (faktor d j v) l c) :
    Ziel d p c := by
  obtain ⟨w,h,t,g⟩ := oben
  obtain ⟨r,z,y,f⟩ := unten t
  refine ⟨w++r,by rw [List.length_append]; omega,y,?_⟩
  intro x hx
  rw [anhang]
  apply f
  change j (lauf d w x) = t
  rw [← faktorLauf v b]
  exact g (j x) ((e x).trans hx)

theorem zwischen [Raum Q] [Raum C] (u : Surj p) (b : BlockStabil d p)
    (g : ¬Atom d p) :
    ∃ (T : Type) (_ : Raum T) (j : Q → T) (l : T → C) (v : Surj j),
      Surj l ∧ (∀ x, l (j x) = p x) ∧ BlockStabil d j ∧
      BlockStabil (faktor d j v) l ∧ anzahl C < anzahl T ∧ anzahl T < anzahl Q := by
  obtain ⟨r,⟨eqv,st,ref⟩,⟨x,y,hxy,nxy⟩,⟨z,w,pzw,nzw⟩⟩ := teilung g
  let R : Setoid Q := ⟨r,eqv⟩
  let j : Q → Quotient R := Quotient.mk R
  let l : Quotient R → C := Quotient.lift p (fun {i k} h => ref i k h)
  have e : ∀ i, l (j i) = p i := fun _ => rfl
  have v : Surj j := fun t => Quotient.exists_rep t
  have sur : Surj l := by
    intro c
    obtain ⟨i,rfl⟩ := u c
    exact ⟨j i,e i⟩
  letI : Raum (Quotient R) := ⟨⟨(alle Q).map j,fun t => by
    obtain ⟨i,rfl⟩ := v t
    exact List.mem_map.mpr ⟨i,inAlle i,rfl⟩⟩⟩
  have bj : BlockStabil d j := by
    intro i k a h
    exact Quotient.sound (s:=R) (st i k a (Quotient.exact h))
  have bl : BlockStabil (faktor d j v) l := by
    intro i k a h
    obtain ⟨t,rfl⟩ := v i
    obtain ⟨f,rfl⟩ := v k
    rw [faktorSchritt v bj,faktorSchritt v bj,e,e]
    exact b t f a h
  refine ⟨Quotient R,inferInstance,j,l,v,sur,e,bj,bl,?_,?_⟩
  · exact echtKlein sur (x:=j z) (y:=j w) pzw (fun q => nzw (Quotient.exact q))
  · exact echtKlein v (x:=x) (y:=y) (Quotient.sound (s:=R) hxy) nxy

end
end Lift
