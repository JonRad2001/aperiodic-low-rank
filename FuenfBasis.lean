import VierRang

/-!
Grundlagen für den Rang-fünf-Fall. Es gelten die Konventionen und
Quellen aus FuenfRang.md. Bilder von Atombereichen mit mindestens
vier Punkten überlappen in einem gemeinsamen Fünferbild.
-/

namespace Fuenf
open Bildpaar Atomordnung Hindernis ZweiUnten Finset
variable {n k c : ℕ} {d : Aut n k} {π : Fin n → Fin c}
  {E R : Fin n → Fin n → Prop} {a : Fin k}

abbrev Img (d : Aut n k) (a : Fin k) : Finset (Fin n) :=
  univ.image (fun i => d i a)

lemma in_img (d : Aut n k) (a : Fin k) (x : Fin n) : d x a ∈ Img d a :=
  mem_image_of_mem _ (mem_univ _)

lemma image_iff (d : Aut n k) (a : Fin k) (x : Fin n) :
    x ∈ Img d a ↔ OnImage d a x := by simp [Img,OnImage]

abbrev InSet (S : Finset (Fin n)) := fun i => i ∈ S

noncomputable def extremal (R : Fin n → Fin n → Prop) (S : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact S.filter fun i => ∀ j ∈ S, R i j → j = i

lemma extremal_iff (R : Fin n → Fin n → Prop) (S : Finset (Fin n)) (x) :
    x ∈ extremal R S ↔ x ∈ S ∧ ∀ j ∈ S, R x j → j = x := by
  classical
  exact mem_filter

lemma above (o : Inside d π R) (S : Finset (Fin n)) (x) (hx : x ∈ S) :
    ∃ y ∈ extremal R S, R x y := by
  obtain ⟨y,hy,r,h⟩ := extremum R o.refl o.anti o.trans (InSet S) x hx
  exact ⟨y,(extremal_iff _ _ _).mpr ⟨hy,h⟩,r⟩

lemma min_image (o : Inside d π R) (a : Fin k) (i)
    (hi : i ∈ extremal (rev R) (Img d a)) : ∃ t ∈ high (rev R), d t a = i := by
  obtain ⟨mem,small⟩ := (extremal_iff _ _ _).mp hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp mem
  obtain ⟨t,ht,le⟩ := o.dual.above j
  exact ⟨t,ht,small _ (in_img _ _ _) (o.stable a _ _ le)⟩

lemma four_le (o : Inside d π R) (S : Finset (Fin n))
    (notf : ¬ Vierer.ForkFree R (InSet S)) : 4 ≤ S.card := by
  unfold Vierer.ForkFree at notf
  push Not at notf
  obtain ⟨x,z,y,w,hx,hz,hy,hw,xy,zy,zw,nxz,nzx,nyw,nwy⟩ := notf
  have xz : x ≠ z := fun e => nxz (e ▸ o.refl _)
  have xny : x ≠ y := fun e => nzx (e.symm ▸ zy)
  have xw : x ≠ w := fun e => nzx (e.symm ▸ zw)
  have zny : z ≠ y := fun e => nxz (e.symm ▸ xy)
  have znw : z ≠ w := fun e => nwy (e ▸ zy)
  have yw : y ≠ w := fun e => nyw (e ▸ o.refl _)
  have sub : ({x,z,y,w} : Finset (Fin n)) ⊆ S := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact hx
    · exact hz
    · exact hy
    · exact hw
  have card : ({x,z,y,w} : Finset (Fin n)).card = 4 := by
    simp [xz,xny,xw,zny,znw,yw]
  exact card ▸ card_le_card sub

/-- Alle Daten außer den Extremenzahlen. -/
structure Basis (d : Aut n k) (a : Fin k) (π : Fin n → Fin c)
    (E R : Fin n → Fin n → Prop) : Prop where
  f : Failure d
  atom : Atom d E
  p : Blocks d E π
  o : Ordered d E R
  cap : (Img d a).card ≤ 5

lemma Basis.ord (b : Basis d a π E R) : Inside d π R := b.p.inside b.o

lemma Basis.dual (b : Basis d a π E R) : Basis d a π E (rev R) :=
  ⟨b.f,b.atom,b.p,b.o.dual b.p.eqv,b.cap⟩

lemma Basis.ne (b : Basis d a π E R) : (Img d a).Nonempty :=
  ⟨_,in_img d a ⟨0,b.f.pos⟩⟩

theorem Basis.joined (b : Basis d a π E R) : Joined R (InSet (Img d a)) := by
  classical
  let B (i : Fin n) := (univ.filter (E i)).image (fun x => d x a)
  have iffB (i y) : y ∈ B i ↔ ∃ x, E i x ∧ act d [a] x = y := by
    simp [B,act]
  have sub (i) : B i ⊆ Img d a := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact in_img _ _ _
  have count (i) : 4 ≤ (B i).card := by
    apply four_le b.ord
    intro ff
    apply forced_four b.f b.atom b.p b.o i a
    exact fun _ _ _ _ h g k l => ff _ _ _ _ ((iffB _ _).mpr h) ((iffB _ _).mpr g)
      ((iffB _ _).mpr k) ((iffB _ _).mpr l)
  have meet (i j) : ∃ z, z ∈ B i ∧ z ∈ B j := by
    by_contra! h
    have dis : Disjoint (B i) (B j) := disjoint_left.mpr h
    have le := le_trans (card_le_card (union_subset (sub i) (sub j))) b.cap
    rw [card_union_of_disjoint dis] at le
    have := count i
    have := count j
    omega
  intro C hc
  have constB (i) (x y) (hx : x ∈ B i) (hy : y ∈ B i) : C x ↔ C y := by
    apply image_joined b.o _ (block_joined b.atom b.o i) [a] C _ x y
      ((iffB _ _).mp hx) ((iffB _ _).mp hy)
    intro l r hl hr lr
    exact hc _ _ (sub i ((iffB _ _).mpr hl)) (sub i ((iffB _ _).mpr hr)) lr
  intro x y hx hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  obtain ⟨z,iz,jz⟩ := meet i j
  exact (constB i _ _ ((iffB _ _).mpr ⟨i,b.p.eqv.refl _,rfl⟩) iz).trans
    (constB j _ _ jz ((iffB _ _).mpr ⟨j,b.p.eqv.refl _,rfl⟩))

lemma Basis.no_top (b : Basis d a π E R) (z : Fin n) :
    ¬ ∀ i ∈ Img d a, R i z := by
  intro h
  let j := π ⟨0,b.f.pos⟩
  apply no_letter b.p b.ord b.f j
  exact ⟨[a],by simp,.inl ⟨z,fun x _ => h _ (in_img d a x)⟩⟩

lemma Basis.two (b : Basis d a π E R) : 2 ≤ (extremal R (Img d a)).card := by
  obtain ⟨x,hx⟩ := b.ne
  obtain ⟨z,hz,_⟩ := above b.ord _ x hx
  by_contra h
  have one : (extremal R (Img d a)).card ≤ 1 := by omega
  apply b.no_top z
  intro y hy
  obtain ⟨t,ht,r⟩ := above b.ord _ y hy
  rwa [card_le_one.mp one t ht z hz] at r

lemma Basis.disjoint (b : Basis d a π E R) :
    Disjoint (extremal (rev R) (Img d a)) (extremal R (Img d a)) := by
  apply disjoint_left.mpr
  intro x h g
  obtain ⟨hx,low⟩ := (extremal_iff _ _ _).mp h
  have hi := ((extremal_iff _ _ _).mp g).2
  have pass (i j) (iS : i ∈ Img d a) (jS : j ∈ Img d a) (ij : R i j) :
      x = i ↔ x = j := by
    constructor
    · intro e
      subst i
      exact (hi _ jS ij).symm
    · intro e
      subst j
      exact (low _ iS ij).symm
  apply b.no_top x
  intro i iS
  have eq := (b.joined (fun y => x = y) pass _ _ hx iS).mp rfl
  rw [← eq]
  exact b.o.refl _

lemma Basis.extrema_count (b : Basis d a π E R) :
    (extremal (rev R) (Img d a)).card + (extremal R (Img d a)).card ≤ 5 := by
  rw [← card_union_of_disjoint b.disjoint]
  apply le_trans _ b.cap
  apply card_le_card
  exact union_subset (fun _ h => ((extremal_iff _ _ _).mp h).1)
    (fun _ h => ((extremal_iff _ _ _).mp h).1)

lemma Basis.end_bound (b : Basis d a π E R) (u : List (Fin k))
    (cost : u.length + 1 ≤ (high (rev R)).card) (z : Fin n) :
    ¬ ∀ i, R (act d u i) z := by
  intro h
  obtain ⟨v,hv,all⟩ := b.ord.send_top b.f.strong z
  apply b.f.bad
  refine ⟨u ++ v,by rw [List.length_append]; omega,act d v z,?_⟩
  intro i
  rw [append_act]
  exact all _ (h i)

lemma Basis.end_after (b : Basis d a π E R) (h : List (Fin k))
    (cost : h.length + 2 ≤ (high (rev R)).card) (z : Fin n) :
    ¬ ∀ i ∈ Img d a, R (act d h i) z := by
  intro g
  apply b.end_bound ([a] ++ h) (by simp only [List.length_append,List.length_singleton]; omega) z
  intro i
  rw [append_act]
  exact g _ (in_img _ _ _)

/-- Kurze Fortsetzungen des Buchstabens haben weiterhin mindestens vier Bilder. -/
lemma Basis.after_four (b : Basis d a π E R) (h : List (Fin k))
    (lo : h.length + 2 ≤ (high (rev R)).card)
    (hi : h.length + 2 ≤ (high R).card) :
    4 ≤ ((Img d a).image (act d h)).card := by
  apply four_le b.ord
  intro ff
  have con : Joined R (InSet ((Img d a).image (act d h))) := by
    have eq : InSet ((Img d a).image (act d h)) =
        (fun y => ∃ x, InSet (Img d a) x ∧ act d h x = y) := by
      funext y
      exact propext mem_image
    rw [eq]
    exact image_joined b.o _ b.joined h
  obtain ⟨x,hx⟩ := b.ne
  rcases Vierer.end_exists b.p.eqv b.o _ ⟨_,mem_image_of_mem (act d h) hx⟩ con ff with
    ⟨z,_,l⟩ | ⟨z,_,u⟩
  · exact b.dual.end_after h hi z (fun _ hy => l _ (mem_image_of_mem _ hy))
  · exact b.end_after h lo z (fun _ hy => u _ (mem_image_of_mem _ hy))

/-- Zwei Minima im Bild mit einem gemeinsamen oberen Nachbarn. -/
structure Two (R : Fin n → Fin n → Prop) (S : Finset (Fin n)) (x z : Fin n) : Prop where
  left : x ∈ S
  right : z ∈ S
  xz : ¬ R x z
  zx : ¬ R z x
  shared : ∃ y ∈ S, R x y ∧ R z y
  cover : ∀ i ∈ S, R x i ∨ R z i

lemma Two.symm {S : Finset (Fin n)} {x z : Fin n} (s : Two R S x z) : Two R S z x := by
  obtain ⟨y,hy,h,g⟩ := s.shared
  exact ⟨s.right,s.left,s.zx,s.xz,⟨y,hy,g,h⟩,fun i hi => (s.cover i hi).symm⟩

theorem Basis.pair (b : Basis d a π E R)
    (two : (extremal (rev R) (Img d a)).card = 2) :
    ∃ x z, Two R (Img d a) x z := by
  obtain ⟨x,z,ne,eq⟩ := card_eq_two.mp two
  have hx : x ∈ extremal (rev R) (Img d a) := by rw [eq]; simp
  have hz : z ∈ extremal (rev R) (Img d a) := by rw [eq]; simp
  obtain ⟨mx,lx⟩ := (extremal_iff _ _ _).mp hx
  obtain ⟨mz,lz⟩ := (extremal_iff _ _ _).mp hz
  have nxz : ¬ R x z := fun h => ne (lz _ mx h)
  have nzx : ¬ R z x := fun h => ne (lx _ mz h).symm
  have cover (i) (hi : i ∈ Img d a) : R x i ∨ R z i := by
    obtain ⟨j,hj,h⟩ := above b.ord.dual _ _ hi
    rw [eq,mem_insert,mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact .inl h
    · exact .inr h
  refine ⟨x,z,mx,mz,nxz,nzx,?_,cover⟩
  by_contra! h
  have pass (i j) (hi : i ∈ Img d a) (hj : j ∈ Img d a) (ij : R i j) :
      R x i ↔ R x j := by
    refine ⟨fun xi => b.o.trans _ _ _ xi ij,?_⟩
    intro xj
    exact (cover i hi).resolve_right (fun zi => h j hj xj (b.o.trans _ _ _ zi ij))
  exact nxz ((b.joined (R x) pass _ _ mx mz).mp (b.o.refl _))

end Fuenf

