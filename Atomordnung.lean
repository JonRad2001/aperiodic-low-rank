import Bildpaar

/-!
Eine stabile partielle Ordnung auf jedem Kongruenzatom. Eigene Variante
von Trahtmans Ordnungssatz für Volkov B2. Bezug zu Qwert-ly, PR 353562,
und zur formalen Lösung von R1.H1. Beweis und Quellen in Vierer.md.
-/

namespace Atomordnung
open Bildpaar Finset
variable {n k c : ℕ} {d : Aut n k} {E R : Fin n → Fin n → Prop}

/-- Ein Farbkriterium für den Zusammenhang im Vergleichsgraphen. -/
def Joined (R : Fin n → Fin n → Prop) (P : Fin n → Prop) : Prop :=
  ∀ C : Fin n → Prop, (∀ x y, P x → P y → R x y → (C x ↔ C y)) →
    ∀ x y, P x → P y → (C x ↔ C y)

structure Ordered (d : Aut n k) (E R : Fin n → Fin n → Prop) : Prop where
  refl : ∀ x, R x x
  anti : ∀ x y, R x y → R y x → x = y
  trans : ∀ x y z, R x y → R y z → R x z
  stable : Stable d R
  sub : ∀ x y, R x y → E x y
  nontriv : ∃ p q, R p q ∧ p ≠ q

lemma Ordered.dual (o : Ordered d E R) (he : Equivalence E) :
    Ordered d E (fun x y => R y x) := by
  obtain ⟨p,q,h,ne⟩ := o.nontriv
  exact ⟨o.refl, fun _ _ f g => o.anti _ _ g f, fun _ _ _ f g => o.trans _ _ _ g f,
    fun a i j f => o.stable a j i f, fun _ _ f => he.symm (o.sub _ _ f), q,p,h,ne.symm⟩

/-- Eine aperiodische Abbildung ist auf einer invarianten Teilmenge,
auf der sie injektiv ist, bereits die Identität. -/
lemma fixed_on (ha : Aperiodic d) (v : List (Fin k)) (S : Finset (Fin n))
    (closed : ∀ x ∈ S, act d v x ∈ S) (inj : Set.InjOn (act d v) (↑S))
    (x : Fin n) (hx : x ∈ S) : x = act d v x := by
  have inside (i : ℕ) : (act d v)^[i] x ∈ S := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact closed _ ih
  have descend (i : ℕ) (e : (act d v)^[i] x = (act d v)^[i+1] x) :
      x = act d v x := by
    induction i with
    | zero => exact e
    | succ i ih =>
      apply ih
      apply inj (inside i) (inside (i+1))
      simpa only [← Function.iterate_succ_apply'] using e
  obtain ⟨i,hi⟩ := ha v
  exact descend i (congrFun hi x)

/-- Ein minimales nichtkonstantes Wortbild S eines einzelnen Blocks
erlaubt auf S nur konstante oder identische Rückkehrabbildungen. -/
theorem order_exists (ha : Aperiodic d) (atom : Atom d E) :
    ∃ R, Ordered d E R := by
  classical
  obtain ⟨he,se,⟨b,t,bt,ne⟩,minimal⟩ := atom
  let B := univ.filter (E b)
  let A (v : List (Fin k)) := B.image (act d v)
  let P (j : ℕ) := ∃ v, 1 < (A v).card ∧ (A v).card = j
  have someP : ∃ j, P j := by
    have bb : b ∈ B := mem_filter.mpr ⟨mem_univ _, he.refl _⟩
    have tb : t ∈ B := mem_filter.mpr ⟨mem_univ _, bt⟩
    exact ⟨_, [], one_lt_card.mpr ⟨_,mem_image_of_mem (act d []) bb,_,
      mem_image_of_mem (act d []) tb,ne⟩,rfl⟩
  obtain ⟨u,large,least⟩ := Nat.find_spec someP
  let S := A u
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp large
  have ep (i j) (hi : i ∈ S) (hj : j ∈ S) : E i j := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact stable_act se u (he.trans (he.symm (mem_filter.mp hx).2) (mem_filter.mp hy).2)
  let C (x) := E b x ∧ act d u x = q
  let R (x y) := E x y ∧ ∀ v, C (act d v x) → C (act d v y)
  have rr (x) : R x x := ⟨he.refl _,fun _ h => h⟩
  have tr (x y z) (h : R x y) (g : R y z) : R x z :=
    ⟨he.trans h.1 g.1,fun v f => g.2 v (h.2 v f)⟩
  have stable : Stable d R := fun a _ _ h => ⟨se a _ _ h.1,fun v => h.2 (a :: v)⟩
  have anti (x y) (h : R x y) (g : R y x) : x = y := by
    let D (i j) := R i j ∧ R j i
    have eqv : Equivalence D := ⟨fun _ => ⟨rr _,rr _⟩,fun f => ⟨f.2,f.1⟩,
      fun f u => ⟨tr _ _ _ f.1 u.1,tr _ _ _ u.2 f.2⟩⟩
    obtain ⟨i,hi,ip⟩ := mem_image.mp hp
    obtain ⟨j,hj,jq⟩ := mem_image.mp hq
    have diff : ¬ D i j := by
      intro dij
      have e := (dij.2.2 [] ⟨(mem_filter.mp hj).2,jq⟩).2
      exact pq (ip.symm.trans e)
    exact minimal D eqv (fun a l r f => ⟨stable a l r f.1,stable a r l f.2⟩)
      (fun _ _ f => f.1.1) ⟨i,j,he.trans (he.symm (mem_filter.mp hi).2) (mem_filter.mp hj).2,
        diff⟩ x y ⟨h,g⟩
  refine ⟨R,rr,anti,tr,stable,fun _ _ h => h.1,p,q,⟨ep p q hp hq,?_⟩,pq⟩
  intro v hit
  have back (x) (hx : x ∈ S) : E b (act d v x) :=
    he.trans hit.1 (stable_act se v (ep _ _ hp hx))
  refine ⟨back q hq,?_⟩
  by_contra miss
  let f := act d (v ++ u)
  have fp : f p = q := by rw [show f p = _ from append_act d v u p]; exact hit.2
  have fq : f q ≠ q := by unfold f; rwa [append_act]
  have closed (x) (hx : x ∈ S) : f x ∈ S := by
    unfold f
    rw [append_act]
    exact mem_image_of_mem (act d u) (show act d v x ∈ B from
      mem_filter.mpr ⟨mem_univ _,back _ hx⟩)
  have eq : S.image f = A (u ++ (v ++ u)) := by
    ext z
    simp only [A,S,f,mem_image,append_act]
    constructor
    · rintro ⟨y,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,rfl⟩
  have big : 1 < (S.image f).card :=
    one_lt_card.mpr ⟨_,mem_image_of_mem f hp,_,mem_image_of_mem f hq,
      fun h => fq (h.symm.trans fp)⟩
  have le : S.card ≤ (S.image f).card := by
    change (A u).card ≤ _
    rw [least]
    exact Nat.find_min' someP ⟨u ++ (v ++ u),by rwa [← eq],congrArg card eq.symm⟩
  have inj := card_image_iff.mp (le_antisymm (card_image_le (s := S) (f := f)) le)
  exact pq ((fixed_on ha (v ++ u) S closed inj p hp).trans fp)

/-- Die Vergleichskomponenten sind genau die Blöcke des Atoms. -/
lemma block_joined (atom : Atom d E) (o : Ordered d E R) (b : Fin n) :
    Joined R (E b) := by
  obtain ⟨he,se,_,minimal⟩ := atom
  intro C hc x y hx hy
  let D (i j) := E i j ∧ ∀ v, E b (act d v i) → (C (act d v i) ↔ C (act d v j))
  have eqv : Equivalence D := by
    refine ⟨fun _ => ⟨he.refl _,fun _ _ => Iff.rfl⟩,?_,?_⟩
    · intro i j h
      exact ⟨he.symm h.1,fun v f => (h.2 v (he.trans f (stable_act se v (he.symm h.1)))).symm⟩
    · intro i j l h g
      exact ⟨he.trans h.1 g.1,fun v f => (h.2 v f).trans
        (g.2 v (he.trans f (stable_act se v h.1)))⟩
  have sd : Stable d D := fun a _ _ h => ⟨se a _ _ h.1,fun v => h.2 (a :: v)⟩
  obtain ⟨p,q,rpq,ne⟩ := o.nontriv
  have dpq : D p q := ⟨o.sub _ _ rpq,fun v f => hc _ _ f
    (he.trans f (stable_act se v (o.sub _ _ rpq))) (stable_act o.stable v rpq)⟩
  have dxy : D x y := by
    by_contra h
    exact ne (minimal D eqv sd (fun _ _ g => g.1)
      ⟨x,y,he.trans (he.symm hx) hy,h⟩ _ _ dpq)
  exact dxy.2 [] hx

lemma image_joined (o : Ordered d E R) (P : Fin n → Prop) (j : Joined R P)
    (v : List (Fin k)) : Joined R (fun y => ∃ x, P x ∧ act d v x = y) := by
  rintro C hc _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  exact j (fun z => C (act d v z)) (fun l r hl hr e =>
    hc _ _ ⟨l,hl,rfl⟩ ⟨r,hr,rfl⟩ (stable_act o.stable v e)) x y hx hy

end Atomordnung

