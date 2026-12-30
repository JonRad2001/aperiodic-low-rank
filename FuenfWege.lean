import FuenfZwei

/-!
Kurze Wege zu Teilmengen der globalen Minimalpunkte und ihren
Bildfasern. Die Projektion stammt aus der Reduktion R1 von Qwert-ly.
-/

namespace Fuenf
open Bildpaar Atomordnung Hindernis ZweiUnten Finset
variable {n k c : ℕ} {d : Aut n k} {π : Fin n → Fin c}
  {E R : Fin n → Fin n → Prop} {a : Fin k} {x z : Fin n}

noncomputable abbrev L (R : Fin n → Fin n → Prop) := high (rev R)
noncomputable abbrev B (d : Aut n k) (a : Fin k) (R : Fin n → Fin n → Prop) :=
  extremal (rev R) (Img d a)

noncomputable def pre (d : Aut n k) (a : Fin k) (R : Fin n → Fin n → Prop)
    (Z : Finset (Fin n)) : Finset (Fin n) :=
  (L R).filter (fun t => d t a ∈ Z)

noncomputable abbrev fiber (d : Aut n k) (a : Fin k) (R : Fin n → Fin n → Prop) (x : Fin n) :=
  pre d a R {x}

lemma pre_iff (d : Aut n k) (a : Fin k) (R : Fin n → Fin n → Prop) (Z) (t) :
    t ∈ pre d a R Z ↔ t ∈ L R ∧ d t a ∈ Z := mem_filter

lemma fiber_iff (d : Aut n k) (a : Fin k) (R : Fin n → Fin n → Prop) (x t) :
    t ∈ fiber d a R x ↔ t ∈ L R ∧ d t a = x := by
  simp only [fiber,pre_iff,mem_singleton]

lemma pre_sub (d : Aut n k) (a : Fin k) (R : Fin n → Fin n → Prop) (Z) :
    pre d a R Z ⊆ L R := filter_subset _ _

lemma fiber_pos (o : Inside d π R) (hx : x ∈ B d a R) : 1 ≤ (fiber d a R x).card := by
  obtain ⟨i,hi,e⟩ := min_image o a _ hx
  exact card_pos.mpr ⟨i,(fiber_iff _ _ _ _ _).mpr ⟨hi,e⟩⟩

lemma fiber_dis (d : Aut n k) (a : Fin k) (R : Fin n → Fin n → Prop) (e : x ≠ z) :
    Disjoint (fiber d a R x) (fiber d a R z) := by
  apply disjoint_left.mpr
  intro t hx hz
  exact e (((fiber_iff _ _ _ _ _).mp hx).2.symm.trans ((fiber_iff _ _ _ _ _).mp hz).2)

lemma fiber_pair (d : Aut n k) (a : Fin k) (R : Fin n → Fin n → Prop) (e : x ≠ z) :
    (fiber d a R x).card + (fiber d a R z).card = (pre d a R {x,z}).card := by
  have eq : pre d a R {x,z} = fiber d a R x ∪ fiber d a R z := by
    ext t
    simp only [pre_iff,mem_insert,mem_singleton,mem_union,and_or_left]
  rw [eq,card_union_of_disjoint (fiber_dis d a R e)]

lemma fiber_three (d : Aut n k) (a : Fin k) (R : Fin n → Fin n → Prop)
    {y : Fin n} (xz : x ≠ z) (xy : x ≠ y) (zy : z ≠ y) :
    (fiber d a R x).card + (fiber d a R z).card + (fiber d a R y).card ≤ (L R).card := by
  have dis := disjoint_union_left.mpr ⟨fiber_dis d a R xy,fiber_dis d a R zy⟩
  have sub : (fiber d a R x ∪ fiber d a R z) ∪ fiber d a R y ⊆ L R :=
    union_subset (union_subset (pre_sub _ _ _ _) (pre_sub _ _ _ _)) (pre_sub _ _ _ _)
  rw [← card_union_of_disjoint (fiber_dis d a R xz),← card_union_of_disjoint dis]
  exact card_le_card sub

/-- Jeder der Startpunkte ist ein globaler Minimalpunkt. Die Länge
wird durch die Zahl außerhalb des Ziels und die Zahl der Starts begrenzt. -/
theorem visit_set (b : Basis d a π E R) (T : Finset (Fin n)) (sub : T ⊆ L R)
    (ne : T.Nonempty) (F : Finset (Fin n)) (inc : F ⊆ L R) (hn : F.Nonempty) :
    ∃ i ∈ F, ∃ v : List (Fin k), v.length ≤ (L R).card + 1 - (T.card + F.card) ∧
      ∃ t ∈ T, R t (act d v i) := by
  classical
  choose r hr low using b.ord.dual.above
  let g : Aut n k := fun i j => r (d i j)
  have below (w : List (Fin k)) (i j) (ij : R i j) :
      R (act g w i) (act d w j) := by
    induction w generalizing i j with
    | nil => exact ij
    | cons l w ih =>
      exact ih (g i l) (d j l) (b.o.trans _ _ _ (low (d i l)) (b.o.stable l _ _ ij))
  have reach (i) (_ : i ∈ L R) : ∃ v, act g v i ∈ T := by
    obtain ⟨j,hj⟩ := ne
    obtain ⟨v,hv⟩ := b.f.strong i j
    have h := below v _ _ (b.o.refl i)
    rw [hv] at h
    have eq : act g v i = j := (high_iff (rev R) j).mp (sub hj) _ h
    exact ⟨v,eq.symm ▸ hj⟩
  obtain ⟨i,hi,v,hv,hit⟩ := route_set g (L R) T sub (fun _ _ _ => hr _) reach _ inc hn
  exact ⟨i,hi,v,hv,_,hit,below v _ _ (b.o.refl _)⟩

lemma visit (b : Basis d a π E R) (T : Finset (Fin n)) (sub : T ⊆ L R)
    (ne : T.Nonempty) (x : Fin n) :
    ∃ v : List (Fin k), v.length + T.card ≤ (L R).card ∧
      ∃ t ∈ T, R (d t a) (act d (v ++ [a]) x) := by
  obtain ⟨i,hi,ix⟩ := b.ord.dual.above x
  obtain ⟨j,hj,v,hv,t,ht,le⟩ := visit_set b T sub ne {i} (singleton_subset_iff.mpr hi)
    (singleton_nonempty _)
  have e := mem_singleton.mp hj
  subst j
  rw [card_singleton] at hv
  have := card_le_card sub
  refine ⟨v,by omega,t,ht,?_⟩
  rw [append_act]
  exact b.o.stable a _ _ (b.o.trans _ _ _ le (stable_act b.o.stable v ix))

lemma visit_pre (b : Basis d a π E R) (Z : Finset (Fin n)) (ne : (pre d a R Z).Nonempty)
    (x : Fin n) :
    ∃ v : List (Fin k), v.length + (pre d a R Z).card ≤ (L R).card ∧
      ∃ i ∈ Z, R i (act d (v ++ [a]) x) := by
  obtain ⟨v,hv,t,ht,hit⟩ := visit b _ (pre_sub d a R Z) ne x
  exact ⟨v,hv,_,((pre_iff _ _ _ _ _).mp ht).2,hit⟩

lemma visit_out (b : Basis d a π E R) (Z : Finset (Fin n))
    (small : (pre d a R Z).card < (L R).card) (x : Fin n) :
    ∃ v : List (Fin k), v.length ≤ (pre d a R Z).card ∧
      ∃ i ∈ Img d a, i ∉ Z ∧ R i (act d (v ++ [a]) x) := by
  have card := card_sdiff_of_subset (pre_sub d a R Z)
  have pos : (L R \ pre d a R Z).Nonempty := card_pos.mp (by omega)
  obtain ⟨v,hv,t,ht,hit⟩ := visit b _ sdiff_subset pos x
  obtain ⟨tL,nt⟩ := mem_sdiff.mp ht
  exact ⟨v,by omega,d t a,in_img _ _ _,fun h => nt ((pre_iff _ _ _ _ _).mpr ⟨tL,h⟩),hit⟩

lemma land (d : Aut n k) (a : Fin k) (v : List (Fin k)) (x) :
    act d (v ++ [a]) x ∈ Img d a := by
  rw [append_act]
  exact in_img _ _ _

/-- Entweder ein einziger Weg an beiden Startpunkten oder ein Weg
von einem der beiden Punkte mit einem Schritt Ersparnis. -/
lemma visit_two (b : Basis d a π E R) (Z : Finset (Fin n)) (ne : (pre d a R Z).Nonempty)
    (x z : Fin n) :
    (∃ v : List (Fin k), v.length + (pre d a R Z).card ≤ (L R).card ∧
      ∃ i ∈ Z, R i (act d (v ++ [a]) x) ∧ R i (act d (v ++ [a]) z)) ∨
    (∃ v : List (Fin k), v.length ≤ (L R).card - ((pre d a R Z).card + 1) ∧
      ∃ i ∈ Z, R i (act d (v ++ [a]) x) ∨ R i (act d (v ++ [a]) z)) := by
  obtain ⟨i,hi,ix⟩ := b.ord.dual.above x
  obtain ⟨j,hj,jz⟩ := b.ord.dual.above z
  by_cases same : i = j
  · subst j
    obtain ⟨v,hv,t,ht,hit⟩ := visit b _ (pre_sub d a R Z) ne i
    exact .inl ⟨v,hv,_,((pre_iff _ _ _ _ _).mp ht).2,
      b.o.trans _ _ _ hit (stable_act b.o.stable _ ix),
      b.o.trans _ _ _ hit (stable_act b.o.stable _ jz)⟩
  have inc : ({i,j} : Finset (Fin n)) ⊆ L R := insert_subset hi (singleton_subset_iff.mpr hj)
  obtain ⟨u,hu,v,hv,t,ht,hit⟩ := visit_set b _ (pre_sub d a R Z) ne _ inc
    (insert_nonempty _ _)
  rw [card_pair same] at hv
  refine .inr ⟨v,by omega,_,((pre_iff _ _ _ _ _).mp ht).2,?_⟩
  rcases mem_insert.mp hu with e | e
  · subst u
    left
    rw [append_act]
    exact b.o.stable _ _ _ (b.o.trans _ _ _ hit (stable_act b.o.stable v ix))
  · have g := mem_singleton.mp e
    subst u
    right
    rw [append_act]
    exact b.o.stable _ _ _ (b.o.trans _ _ _ hit (stable_act b.o.stable v jz))

end Fuenf

