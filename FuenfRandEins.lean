import VierPaar
import VierDicht
import FuenfDrei

/-!
Der Fall mit vier globalen und drei bildinternen Minimalpunkten.
Bei mindestens fünf globalen Maximalpunkten sind Wörter bis Länge
fünf mit einer unteren Schranke durch VierDicht ausgeschlossen.
-/

namespace Fuenf
open Bildpaar Atomordnung Hindernis ZweiUnten Finset
variable {n k c : ℕ} {d : Aut n k} {π : Fin n → Fin c}
  {E R : Fin n → Fin n → Prop} {a : Fin k} {x z : Fin n}
variable {Y W : Fin n} {C : Finset (Fin n)}
open Schranken VierRegeln
variable {y : Fin n}

lemma Basis.finish_four (b : Basis d a π E R) (four : (L R).card = 4)
    (many : 5 ≤ (high R).card) (h : List (Fin k)) (cost : h.length ≤ 4) (z : Fin n)
    (all : ∀ i ∈ B d a R, R z (act d h i)) : False := by
  apply VierRegeln.no_five (Four.of_basis b four (le_trans (by decide : 4 ≤ 5) many)) many
  refine ⟨z,(in_H _ _ _ _).mpr ⟨[a] ++ h,by
    simp only [List.length_append,List.length_singleton]
    omega,?_⟩⟩
  intro t
  obtain ⟨i,hi,it⟩ := above b.ord.dual _ _ (in_img d a t)
  rw [append_act]
  exact b.o.trans _ _ _ (all _ hi) (stable_act b.o.stable h it)

structure Edge (d : Aut n k) (a : Fin k) (π : Fin n → Fin c)
    (E R : Fin n → Fin n → Prop) (Y W : Fin n) (C : Finset (Fin n)) : Prop
    extends Flat d a π E R Y W where
  four : (L R).card = 4
  many : 5 ≤ (high R).card
  eq : C = common d a R Y W

lemma Edge.min_four (b : Edge d a π E R Y W C) : Four d π R :=
  Four.of_basis b.toBasis b.four (le_trans (by decide : 4 ≤ 5) b.many)

lemma Edge.finish (b : Edge d a π E R Y W C) (h : List (Fin k))
    (cost : h.length ≤ 4) (z : Fin n)
    (all : ∀ i ∈ B d a R, R z (act d h i)) : False :=
  b.finish_four b.four b.many h cost z all

lemma Edge.member (b : Edge d a π E R Y W C) {i} (hi : i ∈ C) :
    i ∈ B d a R ∧ R i Y ∧ R i W :=
  (common_iff _ _ _ _ _ _).mp (b.eq ▸ hi)

lemma Edge.step (b : Edge d a π E R Y W C) {i} (hi : i ∈ C) (v : List (Fin k))
    (cost : v.length ≤ 1) : act d (v ++ [a]) i ∈ C := by
  obtain ⟨_,iy,iw⟩ := b.member hi
  obtain ⟨y,w⟩ := b.holds v (by rw [b.four]; omega)
  rw [b.eq]
  exact b.both _ (land d a v i) (y ▸ stable_act b.o.stable (v ++ [a]) iy)
    (w ▸ stable_act b.o.stable (v ++ [a]) iw)

lemma Edge.change (b : Edge d a π E R Y W C) (hx : x ∈ B d a R)
    (small : (fiber d a R x).card ≤ 1) :
    ∃ v : List (Fin k), v.length ≤ 1 ∧ act d (v ++ [a]) x ≠ x := by
  obtain ⟨v,hv,i,hi,out,hit⟩ := visit_out b.toBasis {x}
    (show (fiber d a R x).card < (L R).card by rw [b.four]; omega) x
  refine ⟨v,le_trans hv small,?_⟩
  intro e
  rw [e] at hit
  exact out (mem_singleton.mpr (b.bot _ hx _ hi hit))

lemma Edge.pre_size (b : Edge d a π E R Y W C) : 2 ≤ (pre d a R C).card := by
  by_contra h
  obtain ⟨x,hx⟩ := (show C.Nonempty from b.eq.symm ▸ b.has_common)
  obtain ⟨v,hv,i,hi,out,hit⟩ := visit_out b.toBasis C (by rw [b.four]; omega) x
  have mem := b.step hx v (by omega)
  have e := b.bot _ (b.member mem).1 _ hi hit
  exact out (e.symm ▸ mem)

/-- Haben zwei Minima einen gemeinsamen unteren Punkt, wird das ganze
Bild durch ein Paar globaler Minimalpunkte abgedeckt. -/
lemma Edge.separate (b : Edge d a π E R Y W C) (hx : x ∈ B d a R)
    (hy : y ∈ B d a R) (ne : x ≠ y) (i : Fin n) (hi : i ∈ L R)
    (ix : R i x) (iy : R i y) : False := by
  have sub : ({x,y} : Finset (Fin n)) ⊆ B d a R :=
    insert_subset hx (singleton_subset_iff.mpr hy)
  have one : (B d a R \ {x,y}).card = 1 := by
    rw [card_sdiff_of_subset sub,b.three,card_pair ne]
  obtain ⟨z,eq⟩ := card_eq_one.mp one
  obtain ⟨j,hj,jz⟩ := b.ord.dual.above z
  apply no_target (a := a) b.min_four hi hj
  intro t
  obtain ⟨l,hl,le⟩ := above b.ord.dual _ _ (in_img d a t)
  by_cases mem : l ∈ ({x,y} : Finset (Fin n))
  · left
    rw [mem_insert,mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact b.o.trans _ _ _ ix le
    · exact b.o.trans _ _ _ iy le
  · have lz := mem_singleton.mp (eq ▸ (mem_sdiff.mpr ⟨hl,mem⟩ : l ∈ B d a R \ {x,y}))
    subst l
    exact .inr (b.o.trans _ _ _ jz le)

lemma Edge.from_two (b : Edge d a π E R Y W C) (hx : x ∈ B d a R)
    (hy : y ∈ B d a R) (ne : x ≠ y) (T : Finset (Fin n)) (sub : T ⊆ L R)
    (large : 2 ≤ T.card) :
    ∃ v : List (Fin k), v.length ≤ 1 ∧ ∃ t ∈ T,
      R (d t a) (act d (v ++ [a]) x) ∨ R (d t a) (act d (v ++ [a]) y) := by
  obtain ⟨i,hi,ix⟩ := b.ord.dual.above x
  obtain ⟨j,hj,jy⟩ := b.ord.dual.above y
  have diff : i ≠ j := by
    intro e
    subst j
    exact b.separate hx hy ne i hi ix jy
  have inc : ({i,j} : Finset (Fin n)) ⊆ L R :=
    insert_subset hi (singleton_subset_iff.mpr hj)
  obtain ⟨l,hl,v,hv,t,ht,hit⟩ := visit_set b.toBasis _ sub (card_pos.mp (by omega)) _ inc
    (insert_nonempty _ _)
  rw [card_pair diff,b.four] at hv
  refine ⟨v,by omega,t,ht,?_⟩
  rw [mem_insert,mem_singleton] at hl
  rcases hl with rfl | rfl
  · left
    rw [append_act]
    exact b.o.stable _ _ _ (b.o.trans _ _ _ hit (stable_act b.o.stable v ix))
  · right
    rw [append_act]
    exact b.o.stable _ _ _ (b.o.trans _ _ _ hit (stable_act b.o.stable v jy))

lemma Edge.finish3 (b : Edge d a π E R Y W C) (t : Drehung.Triple (B d a R) x y z)
    (h : List (Fin k)) (cost : h.length ≤ 4) (xh : R z (act d h x))
    (yh : R z (act d h y)) (zh : R z (act d h z)) : False := by
  apply b.finish h cost z
  intro i hi
  rcases (t.items _).mp hi with rfl | rfl | rfl
  · exact xh
  · exact yh
  · exact zh

lemma Edge.single_fixed (b : Edge d a π E R Y W C) (eq : C = {z})
    (v : List (Fin k)) (cost : v.length ≤ 1) : act d (v ++ [a]) z = z := by
  have hz : z ∈ C := by rw [eq]; simp
  have mem := b.step hz v cost
  rw [eq] at mem
  exact mem_singleton.mp mem

lemma Edge.exclusive (b : Edge d a π E R Y W C) (eq : C = {z})
    (t : Drehung.Triple (B d a R) x y z) {w : Fin n} (hw : w ∈ Img d a)
    (outside : ¬ R z w) : w = x ∨ w = y := by
  have hz : z ∈ C := by rw [eq]; simp
  obtain ⟨_,zy,zw⟩ := b.member hz
  rcases b.tier w hw with l | rfl | rfl
  · rcases (t.items _).mp l with u | u | u
    · exact .inl u
    · exact .inr u
    · exact (outside (u.symm ▸ b.o.refl _)).elim
  · exact (outside zy).elim
  · exact (outside zw).elim

lemma Edge.one_fast (b : Edge d a π E R Y W C) (eq : C = {z})
    (t : Drehung.Triple (B d a R) x y z)
    (v : List (Fin k)) (len : v.length ≤ 1) (hit : R z (act d (v ++ [a]) x)) :
    False := by
  let f := v ++ [a]
  have pay : f.length ≤ 2 := by simp only [f,List.length_append,List.length_singleton]; omega
  have fz : act d f z = z := b.single_fixed eq v len
  by_cases good : R z (act d f y)
  · exact b.finish3 t f (by omega) hit good (by rw [fz]; exact b.o.refl _)
  have first (g : List (Fin k)) (hg : g.length ≤ 2) (gz : act d g z = z)
      (yg : R z (act d g (act d f y))) : False := by
    apply b.finish3 t (f ++ g) (by rw [List.length_append]; omega)
    · rw [append_act]
      have h := stable_act b.o.stable g hit
      rwa [gz] at h
    · rwa [append_act]
    · rw [append_act,fz,gz]
      exact b.o.refl _
  rcases b.exclusive eq t (land d a v y) good with e | e
  · exact first f pay fz (by change R z (act d f (act d (v ++ [a]) y)); rw [e]; exact hit)
  change act d f y = y at e
  have count := fiber_three d a R t.pq t.pr t.qr
  rw [b.four] at count
  have px := fiber_pos b.ord t.left
  have pz : 2 ≤ (fiber d a R z).card := by
    have := b.pre_size
    rwa [eq] at this
  obtain ⟨u,hu,move⟩ := b.change t.mid (by omega)
  let g := u ++ [a]
  have cost : g.length ≤ 2 := by simp only [g,List.length_append,List.length_singleton]; omega
  have gz : act d g z = z := b.single_fixed eq u hu
  by_cases done : R z (act d g y)
  · exact first g cost gz (by rw [e]; exact done)
  have gx : act d g y = x := (b.exclusive eq t (land d a u y) done).resolve_right move
  have gxz : R z (act d f (act d g x)) := by
    by_cases ok : R z (act d g x)
    · have h := stable_act b.o.stable f ok
      rwa [fz] at h
    rcases b.exclusive eq t (land d a u x) ok with xx | xy
    · change act d g x = x at xx
      rw [xx]
      exact hit
    · exact (no_exchange b.f.ap x y t.pq g xy gx).elim
  exact b.finish3 t (g ++ f) (by rw [List.length_append]; omega)
    (by rw [append_act]; exact gxz) (by rw [append_act,gx]; exact hit)
    (by rw [append_act,gz,fz]; exact b.o.refl _)

lemma Edge.one (b : Edge d a π E R Y W C) (eq : C = {z}) : False := by
  have hz : z ∈ C := by rw [eq]; simp
  have hzB := (b.member hz).1
  have card : ((B d a R).erase z).card = 2 := by rw [card_erase_of_mem hzB,b.three]
  obtain ⟨x,y,xy,set⟩ := card_eq_two.mp card
  have nxz : x ≠ z := (mem_erase.mp (show x ∈ (B d a R).erase z by rw [set]; simp)).1
  have nyz : y ≠ z := (mem_erase.mp (show y ∈ (B d a R).erase z by rw [set]; simp)).1
  have t : Drehung.Triple (B d a R) x y z := by
    refine ⟨xy,nxz,nyz,?_⟩
    intro i
    by_cases same : i = z
    · subst i
      exact iff_of_true hzB (.inr (.inr rfl))
    have iff : i ∈ (B d a R).erase z ↔ i = x ∨ i = y := by
      rw [set,mem_insert,mem_singleton]
    simpa only [mem_erase,ne_eq,same,not_false_eq_true,true_and,or_false] using iff
  obtain ⟨v,hv,l,hl,hit⟩ := b.from_two t.left t.mid xy _ (pre_sub d a R C) b.pre_size
  have e := ((pre_iff _ _ _ _ _).mp hl).2
  rw [eq,mem_singleton] at e
  rw [e] at hit
  rcases hit with h | h
  · exact b.one_fast eq t v hv h
  · exact b.one_fast eq t.flip v hv h

end Fuenf

