import FuenfWege

/-!
Der Fall mit drei unteren und zwei oberen Punkten in FuenfRang.md.
Kleine Gesamtzahlen oben werden durch die duale Zweiankerrechnung
erledigt. Andernfalls bleiben bei kurzen Rückkehrwörtern beide
oberen Punkte fest.
-/

namespace Fuenf
open Bildpaar Atomordnung Hindernis ZweiUnten Finset
variable {n k c : ℕ} {d : Aut n k} {π : Fin n → Fin c}
  {E R : Fin n → Fin n → Prop} {a : Fin k} {x z : Fin n}
variable {Y W : Fin n} {C : Finset (Fin n)}

/-- Erweiterung der Längenrechnung aus ZweiUnten auf ungleiche Extremenzahlen. -/
lemma uneven_larger (s : Shape d a R x z) (o : Inside d π R)
    (hs : Strong d) (ha : Aperiodic d) (large : 4 ≤ (high R).card)
    (lo : 4 ≤ (high (rev R)).card)
    (bound : (high (rev R)).card + 4 ≤ 2 * (high R).card)
    (room : (high (rev R)).card + (high R).card ≤ n)
    (gt : (targets d a R x).card < (targets d a R z).card) : Short d := by
  have count := targets_cover s
  obtain ⟨u,hu,hit⟩ := route hs z (high R) (card_pos.mp (by omega))
  exact hit_cost s o hs ha (card_pos.mp (by omega)) u hit (by omega) (by omega)

theorem uneven (s : Shape d a R x z) (o : Inside d π R)
    (hs : Strong d) (ha : Aperiodic d) (large : 4 ≤ (high R).card)
    (lo : 4 ≤ (high (rev R)).card)
    (bound : (high (rev R)).card + 4 ≤ 2 * (high R).card)
    (room : (high (rev R)).card + (high R).card ≤ n) : Short d := by
  rcases lt_trichotomy (targets d a R x).card (targets d a R z).card with lt | eq | gt
  · exact uneven_larger s o hs ha large lo bound room lt
  · have count := targets_cover s
    have ne := s.moved o
    have reach (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) : ∃ v, act d v i ∈ high R := by
      obtain ⟨j,hj,_⟩ := o.above i
      obtain ⟨v,hv⟩ := hs i j
      exact ⟨v,hv.symm ▸ hj⟩
    obtain ⟨i,hi,u,hu,hit⟩ := route_set d univ (high R) (subset_univ _)
      (fun _ _ _ => mem_univ _) reach {x,z} (subset_univ _) (insert_nonempty _ _)
    rw [card_univ,Fintype.card_fin,card_pair ne.1] at hu
    rcases mem_insert.mp hi with rfl | hz
    · exact hit_cost s.symm o hs ha (card_pos.mp (by omega)) u hit (by omega) (by omega)
    · have h := mem_singleton.mp hz
      subst i
      exact hit_cost s o hs ha (card_pos.mp (by omega)) u hit (by omega) (by omega)
  · exact uneven_larger s.symm o hs ha large lo bound room gt

structure Flat (d : Aut n k) (a : Fin k) (π : Fin n → Fin c)
    (E R : Fin n → Fin n → Prop) (Y W : Fin n) : Prop extends Basis d a π E R where
  three : (B d a R).card = 3
  pairUp : Two (rev R) (Img d a) Y W
  tier : ∀ i ∈ Img d a, i ∈ B d a R ∨ i = Y ∨ i = W

lemma Flat.bot (_b : Flat d a π E R Y W) (x) (hx : x ∈ B d a R) (z)
    (hz : z ∈ Img d a) (le : R z x) : z = x :=
  ((extremal_iff _ _ _).mp hx).2 z hz le

lemma Flat.shape (b : Flat d a π E R Y W) : Shape d a (rev R) Y W := by
  obtain ⟨u,_,uy,uw⟩ := b.pairUp.shared
  refine ⟨b.pairUp.xz,b.pairUp.zx,⟨u,uy,uw⟩,fun i hi =>
    b.pairUp.cover _ ((image_iff _ _ _).mpr hi),?_⟩
  intro i hi le j hj ji
  rcases b.tier i ((image_iff _ _ _).mpr hi) with low | rfl | rfl
  · exact b.bot i low _ ((image_iff _ _ _).mpr hj) ji
  · rcases le with ⟨_,ne⟩ | ⟨h,_⟩
    · exact (ne rfl).elim
    · exact (b.pairUp.zx h).elim
  · rcases le with ⟨h,_⟩ | ⟨_,ne⟩
    · exact (b.pairUp.xz h).elim
    · exact (ne rfl).elim

lemma Basis.flat (b : Basis d a π E R) (three : (B d a R).card = 3) :
    ∃ Y W, Flat d a π E R Y W := by
  have count : (B d a R).card + (extremal R (Img d a)).card ≤ 5 := b.extrema_count
  have many := b.two
  have pair : (extremal R (Img d a)).card = 2 := by omega
  obtain ⟨Y,W,s⟩ := b.dual.pair pair
  have sub : B d a R ∪ extremal R (Img d a) ⊆ Img d a :=
    union_subset (fun _ h => ((extremal_iff _ _ _).mp h).1)
      (fun _ h => ((extremal_iff _ _ _).mp h).1)
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_union_of_disjoint b.disjoint,three,pair]
    exact b.cap)
  refine ⟨Y,W,b,three,s,?_⟩
  intro i hi
  have cases := mem_union.mp (eq.symm ▸ hi : i ∈ B d a R ∪ extremal R (Img d a))
  rcases cases with m | m
  · exact .inl m
  have top := ((extremal_iff _ _ _).mp m).2
  rcases s.cover _ hi with u | u
  · exact .inr (.inl (top Y s.left u).symm)
  · exact .inr (.inr (top W s.right u).symm)

lemma Flat.spread (b : Flat d a π E R Y W) (large : 5 ≤ (L R).card)
    (orient : (L R).card ≤ (high R).card) :
    2 * (L R).card ≤ (high R).card + 3 := by
  have room : (L R).card + (high R).card ≤ n := VierRang.room b.f b.atom b.p b.o
  by_contra h
  apply b.f.bad
  exact uneven b.shape b.ord.dual b.f.strong b.f.ap
    (show 4 ≤ (L R).card by omega) (show 4 ≤ (high R).card by omega)
    (show (high R).card + 4 ≤ 2 * (L R).card by omega)
    (show (high R).card + (L R).card ≤ n by omega)

/-- Gemeinsame untere Nachbarn. -/
noncomputable def common (d : Aut n k) (a : Fin k) (R : Fin n → Fin n → Prop)
    (Y W : Fin n) : Finset (Fin n) := by
  classical
  exact (B d a R).filter fun i => R i Y ∧ R i W

lemma common_iff (d : Aut n k) (a : Fin k) (R : Fin n → Fin n → Prop) (Y W i) :
    i ∈ common d a R Y W ↔ i ∈ B d a R ∧ R i Y ∧ R i W := by
  classical
  exact mem_filter

lemma Flat.both (b : Flat d a π E R Y W) (x) (hx : x ∈ Img d a)
    (xy : R x Y) (xw : R x W) : x ∈ common d a R Y W := by
  refine (common_iff _ _ _ _ _ _).mpr ⟨?_,xy,xw⟩
  rcases b.tier x hx with low | rfl | rfl
  · exact low
  · exact (b.pairUp.zx xw).elim
  · exact (b.pairUp.xz xy).elim

lemma Flat.has_common (b : Flat d a π E R Y W) : (common d a R Y W).Nonempty := by
  obtain ⟨x,hx,xy,xw⟩ := b.pairUp.shared
  exact ⟨x,b.both x hx xy xw⟩

lemma Flat.holds (b : Flat d a π E R Y W) (v : List (Fin k))
    (cost : v.length + 3 ≤ (L R).card) :
    act d (v ++ [a]) Y = Y ∧ act d (v ++ [a]) W = W := by
  let h := v ++ [a]
  have len : h.length + 2 ≤ (high (rev R)).card := by
    change h.length + 2 ≤ (L R).card
    simp only [h,List.length_append,List.length_singleton]
    omega
  have ne (z) : ¬ (R (act d h Y) z ∧ R (act d h W) z) := by
    rintro ⟨p,q⟩
    apply b.end_after h len z
    intro t ht
    rcases b.pairUp.cover t ht with g | g
    · exact b.o.trans _ _ _ (stable_act b.o.stable h g) p
    · exact b.o.trans _ _ _ (stable_act b.o.stable h g) q
  obtain ⟨t,_,ty,tw⟩ := b.pairUp.shared
  have nY : act d h Y ∉ B d a R := by
    intro low
    have eq := b.bot _ low _ (land _ _ v t) (stable_act b.o.stable h ty)
    exact ne _ ⟨eq ▸ (show R (act d h t) (act d h W) from stable_act b.o.stable h tw),
      b.o.refl _⟩
  have nW : act d h W ∉ B d a R := by
    intro low
    have eq := b.bot _ low _ (land _ _ v t) (stable_act b.o.stable h tw)
    exact ne _ ⟨b.o.refl _,eq ▸ (show R (act d h t) (act d h Y) from stable_act b.o.stable h ty)⟩
  have diff : act d h Y ≠ act d h W := by
    intro e
    exact ne _ ⟨show R (act d h Y) (act d h W) by rw [e]; exact b.o.refl _,b.o.refl _⟩
  rcases (b.tier _ (land d a v Y)).resolve_left nY with y | y <;>
    rcases (b.tier _ (land d a v W)).resolve_left nW with w | w
  · exact (diff (y.trans w.symm)).elim
  · exact ⟨y,w⟩
  · have e : Y ≠ W := fun eq => b.pairUp.xz (eq ▸ b.o.refl _)
    exact (no_exchange b.f.ap Y W e h y w).elim
  · exact (diff (y.trans w.symm)).elim

structure Wide (d : Aut n k) (a : Fin k) (π : Fin n → Fin c)
    (E R : Fin n → Fin n → Prop) (Y W : Fin n) (C : Finset (Fin n)) : Prop
    extends Flat d a π E R Y W where
  large : 5 ≤ (L R).card
  many : 2 * (L R).card ≤ (high R).card + 3
  eq : C = common d a R Y W

lemma Wide.huge (b : Wide d a π E R Y W C) : 7 ≤ (high R).card := by
  have := b.many
  have := b.large
  omega

lemma Wide.neC (b : Wide d a π E R Y W C) : C.Nonempty :=
  b.eq.symm ▸ b.has_common

lemma Wide.member (b : Wide d a π E R Y W C) {i} (hi : i ∈ C) :
    i ∈ B d a R ∧ R i Y ∧ R i W :=
  (common_iff _ _ _ _ _ _).mp (b.eq ▸ hi)

lemma Wide.step (b : Wide d a π E R Y W C) {i} (hi : i ∈ C)
    (v : List (Fin k)) (cost : v.length + 3 ≤ (L R).card) :
    act d (v ++ [a]) i ∈ C := by
  obtain ⟨_,iy,iw⟩ := b.member hi
  obtain ⟨y,w⟩ := b.holds v cost
  rw [b.eq]
  exact b.both _ (land d a v i) (y ▸ stable_act b.o.stable (v ++ [a]) iy)
    (w ▸ stable_act b.o.stable (v ++ [a]) iw)

lemma Wide.pre_size (b : Wide d a π E R Y W C) :
    (L R).card ≤ (pre d a R C).card + 2 := by
  by_contra h
  obtain ⟨x,hx⟩ := b.neC
  obtain ⟨v,hv,i,hi,out,hit⟩ := visit_out b.toBasis C (by omega) x
  have mem := b.step hx v (by omega)
  have e := b.bot _ (b.member mem).1 _ hi hit
  exact out (e.symm ▸ mem)

lemma Wide.enter (b : Wide d a π E R Y W C) (x : Fin n) :
    ∃ v : List (Fin k), v.length + (pre d a R C).card ≤ (L R).card ∧
      ∃ i ∈ C, R i (act d (v ++ [a]) x) := by
  have := b.large
  have := b.pre_size
  exact visit_pre b.toBasis C (card_pos.mp (by omega)) x

lemma Wide.change (b : Wide d a π E R Y W C) (hx : x ∈ C)
    (small : (fiber d a R x).card + 3 ≤ (L R).card) :
    ∃ v : List (Fin k), v.length ≤ (fiber d a R x).card ∧ act d (v ++ [a]) x ≠ x := by
  obtain ⟨v,hv,i,hi,out,hit⟩ := visit_out b.toBasis {x}
    (show (fiber d a R x).card < (L R).card by omega) x
  refine ⟨v,hv,?_⟩
  intro e
  rw [e] at hit
  exact out (mem_singleton.mpr (b.bot _ (b.member hx).1 _ hi hit))

lemma Wide.lower (b : Wide d a π E R Y W C) (h : List (Fin k))
    (cost : h.length + 2 ≤ (high R).card) (z : Fin n)
    (all : ∀ i ∈ B d a R, R z (act d h i)) : False := by
  apply b.dual.end_after h cost z
  intro t ht
  obtain ⟨i,hi,it⟩ := above b.ord.dual _ _ ht
  exact b.o.trans _ _ _ (all _ hi) (stable_act b.o.stable h it)

end Fuenf

