import FuenfBasis

/-!
Der Fall mit zwei Minimalpunkten in FuenfRang.md. Bei einem
Kreuzungsschritt sind höchstens fünf Punkte mit vier verschiedenen
Bildern möglich. Maximalpunkte bleiben fest, die vierte untere
Position liefert den Widerspruch.
-/

namespace Fuenf
open Bildpaar Atomordnung Hindernis ZweiUnten Finset
variable {n k c : ℕ} {d : Aut n k} {π : Fin n → Fin c}
  {E R : Fin n → Fin n → Prop} {a : Fin k} {x z : Fin n}

lemma Basis.omit_one (b : Basis d a π E R) (h : List (Fin k))
    (into : ∀ i, act d h i ∈ Img d a)
    (lo : h.length + 2 ≤ (high (rev R)).card)
    (hi : h.length + 2 ≤ (high R).card)
    (hx : x ∈ Img d a) (miss : x ∉ (Img d a).image (act d h)) :
    ∀ j ∈ Img d a, j ≠ x → j ∈ (Img d a).image (act d h) := by
  let T := (Img d a).image (act d h)
  have sub : insert x T ⊆ Img d a := by
    intro i he
    rcases mem_insert.mp he with rfl | g
    · exact hx
    · obtain ⟨y,_,rfl⟩ := mem_image.mp g
      exact into y
  have eq : insert x T = Img d a := by
    apply eq_of_subset_of_card_le sub
    rw [card_insert_of_notMem miss]
    exact le_trans b.cap (Nat.succ_le_succ (b.after_four h lo hi))
  intro j hj ne
  exact (mem_insert.mp (eq.symm ▸ hj : j ∈ insert x T)).resolve_left ne

lemma Basis.top_fixed (b : Basis d a π E R) (h : List (Fin k))
    (into : ∀ i, act d h i ∈ Img d a)
    (top : extremal R (Img d a) ⊆ (Img d a).image (act d h)) :
    ∀ j ∈ extremal R (Img d a), act d h j = j := by
  let Y := extremal R (Img d a)
  have sub : Y ⊆ Y.image (act d h) := by
    intro j hj
    obtain ⟨i,hi,eq⟩ := mem_image.mp (top hj)
    obtain ⟨t,ht,it⟩ := above b.ord _ _ hi
    have le := stable_act b.o.stable h it
    rw [eq] at le
    exact mem_image.mpr ⟨t,ht,((extremal_iff _ _ _).mp hj).2 _ (into t) le⟩
  have eq := eq_of_subset_of_card_le sub card_image_le
  have closed (j) (hj : j ∈ Y) : act d h j ∈ Y :=
    eq.symm ▸ (mem_image_of_mem (act d h) hj : act d h j ∈ Y.image (act d h))
  have inj := card_image_iff.mp (congrArg card eq.symm)
  exact fun j hj => (fixed_on b.f.ap h Y closed inj j hj).symm

lemma Basis.four_below (b : Basis d a π E R) {i j : Fin n}
    (mem : ({x,z,i,j} : Finset (Fin n)) ⊆ Img d a)
    (dis : Disjoint ({x,z,i,j} : Finset (Fin n)) (extremal R (Img d a)))
    (xz : x ≠ z) (xi : x ≠ i) (xj : x ≠ j)
    (zi : z ≠ i) (zj : z ≠ j) (ij : i ≠ j) : False := by
  have sub : extremal R (Img d a) ⊆ Img d a := fun _ h => ((extremal_iff _ _ _).mp h).1
  have le := le_trans (card_le_card (union_subset mem sub)) b.cap
  rw [card_union_of_disjoint dis] at le
  have card : ({x,z,i,j} : Finset (Fin n)).card = 4 := by
    simp [xz,xi,xj,zi,zj,ij]
  have := b.two
  omega

/-- Ein echter Zwischenpunkt i über x würde noch einen vierten
Nichtmaximalpunkt ih erfordern. -/
lemma Basis.no_middle (b : Basis d a π E R) (s : Two R (Img d a) x z)
    (h : List (Fin k)) (into : ∀ t, act d h t ∈ Img d a)
    (lo : h.length + 2 ≤ (high (rev R)).card)
    (hi : h.length + 2 ≤ (high R).card)
    (xz' : act d h x = z) (xi : R x (act d h z))
    (nzi : ¬ R z (act d h z)) : False := by
  let i := act d h z
  let j := act d h i
  have xz : x ≠ z := fun e => s.xz (e ▸ b.o.refl _)
  have nx : x ≠ i := fun e => no_exchange b.f.ap x z xz h xz' e.symm
  have nz : z ≠ i := fun e => nzi (show R z i by rw [← e]; exact b.o.refl _)
  have miss : x ∉ (Img d a).image (act d h) := by
    intro bad
    obtain ⟨t,ht,eq⟩ := mem_image.mp bad
    rcases s.cover t ht with p | p
    · have r := stable_act b.o.stable h p
      rw [xz',eq] at r
      exact s.zx r
    · have r := stable_act b.o.stable h p
      rw [eq] at r
      exact nx (b.o.anti _ _ xi r)
  have nmax : x ∉ extremal R (Img d a) := fun e =>
    nx (((extremal_iff _ _ _).mp e).2 _ (into z) xi).symm
  have fixed := b.top_fixed h into (fun y hy => b.omit_one h into lo hi s.left miss y
    ((extremal_iff _ _ _).mp hy).1 (fun e => nmax (e ▸ hy)))
  have zj : R z j := by
    have r := stable_act b.o.stable h xi
    rwa [xz'] at r
  have xj : x ≠ j := fun e => s.zx (e.symm ▸ zj)
  have nj : z ≠ j := fun e => no_exchange b.f.ap z i nz h rfl e.symm
  have ij : i ≠ j := fun e => nzi (show R z i by rw [e]; exact zj)
  have under (y) (hy : y ∈ extremal R (Img d a)) : R j y := by
    have step {t} (ty : R t y) : R (act d h t) y := by
      have r := stable_act b.o.stable h ty
      rwa [fixed y hy] at r
    have zy : R z y := by
      rcases s.cover _ ((extremal_iff _ _ _).mp hy).1 with l | r
      · have u := step l
        rwa [xz'] at u
      · exact r
    exact step (step zy)
  have imax : i ∉ extremal R (Img d a) := fun e => ij (fixed _ e).symm
  have zmax : z ∉ extremal R (Img d a) := fun e => nz (fixed _ e).symm
  have jmax : j ∉ extremal R (Img d a) := by
    intro e
    apply b.no_top j
    intro t ht
    obtain ⟨y,hy,ty⟩ := above b.ord _ _ ht
    rwa [((extremal_iff _ _ _).mp e).2 y ((extremal_iff _ _ _).mp hy).1 (under y hy)] at ty
  refine b.four_below ?_ ?_ xz nx xj nz nj ij
  · intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact s.left
    · exact s.right
    · exact into z
    · exact into i
  · apply disjoint_left.mpr
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact nmax
    · exact zmax
    · exact imax
    · exact jmax

lemma Basis.no_cross (b : Basis d a π E R) (s : Two R (Img d a) x z)
    (h : List (Fin k)) (into : ∀ t, act d h t ∈ Img d a)
    (lo : h.length + 2 ≤ (high (rev R)).card)
    (hi : h.length + 2 ≤ (high R).card)
    (hit : R z (act d h x)) : False := by
  have none (u) : ¬ (R u (act d h x) ∧ R u (act d h z)) := by
    rintro ⟨p,q⟩
    apply b.dual.end_after h hi u
    intro t ht
    rcases s.cover t ht with g | g
    · exact b.o.trans _ _ _ p (stable_act b.o.stable h g)
    · exact b.o.trans _ _ _ q (stable_act b.o.stable h g)
  have nz : ¬ R z (act d h z) := fun e => none z ⟨hit,e⟩
  have back := (s.cover _ (into z)).resolve_right nz
  have nx : ¬ R x (act d h x) := fun e => none x ⟨e,back⟩
  by_cases eq : act d h x = z
  · exact b.no_middle s h into lo hi eq back nz
  have miss : z ∉ (Img d a).image (act d h) := by
    intro bad
    obtain ⟨t,ht,e⟩ := mem_image.mp bad
    rcases s.cover t ht with g | g
    · have p := stable_act b.o.stable h g
      rw [e] at p
      exact eq (b.o.anti _ _ p hit)
    · have p := stable_act b.o.stable h g
      rw [e] at p
      exact s.xz (b.o.trans _ _ _ back p)
  obtain ⟨t,ht,e⟩ := mem_image.mp (b.omit_one h into lo hi s.right miss _ s.left
    (fun e => s.xz (e ▸ b.o.refl _)))
  refine b.no_middle s.symm h into lo hi ?_ hit nx
  rcases s.cover t ht with g | g
  · have p := stable_act b.o.stable h g
    rw [e] at p
    exact (s.zx (b.o.trans _ _ _ hit p)).elim
  · have p := stable_act b.o.stable h g
    rw [e] at p
    exact b.o.anti _ _ p back

lemma Basis.cross_larger (b : Basis d a π E R) (s : Two R (Img d a) x z)
    (large : 5 ≤ (high (rev R)).card) (orient : (high (rev R)).card ≤ (high R).card)
    (ge : (targets d a R x).card ≤ (targets d a R z).card) : False := by
  have sub : high (rev R) ⊆ targets d a R x ∪ targets d a R z := by
    intro t ht
    apply mem_union.mpr
    rcases s.cover _ (in_img _ _ t) with g | g
    · exact .inl ((targets_iff _ _ _ _ _).mpr ⟨ht,g⟩)
    · exact .inr ((targets_iff _ _ _ _ _).mpr ⟨ht,g⟩)
  have le := le_trans (card_le_card sub) (card_union_le _ _)
  obtain ⟨v,hv,toZ⟩ := route_low b.ord b.f.strong a x z (card_pos.mp (by omega))
  refine b.no_cross s (v ++ [a]) ?_ ?_ ?_ toZ
  · intro t
    rw [append_act]
    exact in_img _ _ _
  · simp only [List.length_append,List.length_singleton]
    omega
  · simp only [List.length_append,List.length_singleton]
    omega

theorem Basis.no_two (b : Basis d a π E R) (large : 5 ≤ (high (rev R)).card)
    (orient : (high (rev R)).card ≤ (high R).card)
    (two : (extremal (rev R) (Img d a)).card = 2) : False := by
  obtain ⟨x,z,s⟩ := b.pair two
  rcases le_total (targets d a R x).card (targets d a R z).card with e | e
  · exact b.cross_larger s large orient e
  · exact b.cross_larger s.symm large orient e

end Fuenf

