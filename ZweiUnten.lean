import Hindernis

/-!
Der zentrale neue Schritt aus VierRang.md. Gezielt ein Prädikat auf
Minimalpunkten erreichen. Bei einem Bild mit zwei unteren Ankern wird
entweder ein bestimmter Anker zur Schranke, oder die zweite Anwendung
desselben Rückkehrworts setzt zurück. Die Projektion auf Minimalpunkte
ist aus der Reduktion R1 von Qwert-ly angeregt.
-/

namespace ZweiUnten
open Bildpaar Atomordnung Hindernis Finset
variable {n k c : ℕ} {d : Aut n k} {π : Fin n → Fin c}
  {R : Fin n → Fin n → Prop} {a : Fin k} {x z : Fin n}

/-- Kürzester Weg aus einer Menge in eine andere innerhalb von U.
Eine Anfangsmenge aus zwei Punkten spart bei disjunkten Zielen einen Schritt. -/
theorem route_set (d : Aut n k) (U T : Finset (Fin n)) (sub : T ⊆ U)
    (closed : ∀ i ∈ U, ∀ b, d i b ∈ U)
    (reach : ∀ i ∈ U, ∃ v, act d v i ∈ T)
    (F : Finset (Fin n)) (inc : F ⊆ U) (ne : F.Nonempty) :
    ∃ i ∈ F, ∃ v : List (Fin k), v.length ≤ U.card + 1 - (T.card + F.card) ∧
      act d v i ∈ T := by
  classical
  induction h : U.card - F.card using Nat.strongRecOn generalizing F with
  | ind s ih =>
    by_cases hit : ∃ i ∈ F, i ∈ T
    · obtain ⟨i,hi,ok⟩ := hit
      exact ⟨i,hi,[],Nat.zero_le _,ok⟩
    have away (i) (hi : i ∈ F) : i ∉ T := fun ht => hit ⟨i,hi,ht⟩
    have dis : Disjoint F T := disjoint_left.mpr fun _ hi => away _ hi
    have count : F.card + T.card ≤ U.card := by
      rw [← card_union_of_disjoint dis]
      exact card_le_card (union_subset inc sub)
    obtain ⟨i,hi⟩ := ne
    obtain ⟨v,hv⟩ := reach i (inc hi)
    have leave (w : List (Fin k)) (j : Fin n) (hj : j ∈ F) (out : act d w j ∉ F) :
        ∃ l ∈ F, ∃ b, d l b ∉ F := by
      induction w generalizing j with
      | nil => exact (out hj).elim
      | cons b w h =>
        by_cases stay : d j b ∈ F
        · exact h _ stay out
        · exact ⟨j,hj,b,stay⟩
    obtain ⟨l,hl,b,fresh⟩ := leave v i hi (fun hh => away _ hh hv)
    let G := insert (d l b) F
    have larger : G.card = F.card + 1 := card_insert_of_notMem fresh
    have gu : G ⊆ U := insert_subset (closed l (inc hl) b) inc
    have cu := card_le_card gu
    obtain ⟨j,hj,w,hw,finish⟩ := ih (U.card - G.card) (by omega) G gu
      (insert_nonempty _ _) rfl
    rcases mem_insert.mp hj with rfl | old
    · exact ⟨l,hl,b :: w,by rw [List.length_cons]; omega,finish⟩
    · exact ⟨j,old,w,by omega,finish⟩

noncomputable def targets (d : Aut n k) (a : Fin k) (R : Fin n → Fin n → Prop)
    (z : Fin n) : Finset (Fin n) := by
  classical
  exact (high (rev R)).filter fun i => R z (d i a)

lemma targets_iff (d : Aut n k) (a : Fin k) (R : Fin n → Fin n → Prop) (z i : Fin n) :
    i ∈ targets d a R z ↔ i ∈ high (rev R) ∧ R z (d i a) := by
  classical
  exact mem_filter

/-- Nur die Minimalpunkte außerhalb des Ziels kosten Buchstaben.
Der Ausgangspunkt selbst muss nicht minimal sein. -/
theorem route_low (o : Inside d π R) (hs : Strong d) (a : Fin k) (x z : Fin n)
    (ne : (targets d a R z).Nonempty) :
    ∃ v : List (Fin k), v.length ≤ (high (rev R)).card - (targets d a R z).card ∧
      R z (act d (v ++ [a]) x) := by
  classical
  let L := high (rev R)
  let T := targets d a R z
  have sub : T ⊆ L := fun i hi => ((targets_iff _ _ _ _ _).mp hi).1
  choose r hr low using o.dual.above
  let g : Aut n k := fun i b => r (d i b)
  have below (w : List (Fin k)) (i j) (ij : R i j) :
      R (act g w i) (act d w j) := by
    induction w generalizing i j with
    | nil => exact ij
    | cons b w ih =>
      exact ih (g i b) (d j b) (o.trans _ _ _ (low (d i b)) (o.stable b _ _ ij))
  have reach (i) (_ : i ∈ L) : ∃ v, act g v i ∈ T := by
    obtain ⟨j,hj⟩ := ne
    obtain ⟨v,hv⟩ := hs i j
    have h := below v _ _ (o.refl i)
    rw [hv] at h
    have e : act g v i = j := (high_iff (rev R) j).mp (sub hj) _ h
    exact ⟨v,e.symm ▸ hj⟩
  have one : {r x} ⊆ L := singleton_subset_iff.mpr (hr x)
  obtain ⟨i,hi,v,hv,hit⟩ := route_set g L T sub (fun _ _ _ => hr _) reach _ one
    (singleton_nonempty _)
  have eq := mem_singleton.mp hi
  subst i
  rw [card_singleton] at hv
  refine ⟨v,by change v.length ≤ L.card - T.card; omega,?_⟩
  rw [append_act]
  exact o.trans _ _ _ ((targets_iff _ _ _ _ _).mp hit).2
    (o.stable a _ _ (below v _ _ (low x)))

/-- Das Buchstabenbild wird von zwei unvergleichbaren Punkten mit
gemeinsamer oberer Schranke erzeugt. Alle Punkte strikt darüber
sind im Bild maximal. -/
structure Shape (d : Aut n k) (a : Fin k) (R : Fin n → Fin n → Prop)
    (x z : Fin n) : Prop where
  xz : ¬ R x z
  zx : ¬ R z x
  shared : ∃ y, R x y ∧ R z y
  cover : ∀ i, OnImage d a i → R x i ∨ R z i
  maximal : ∀ i, OnImage d a i → ((R x i ∧ x ≠ i) ∨ (R z i ∧ z ≠ i)) →
    ∀ j, OnImage d a j → R i j → j = i

lemma Shape.symm (s : Shape d a R x z) : Shape d a R z x := by
  obtain ⟨y,h,g⟩ := s.shared
  exact ⟨s.zx,s.xz,⟨y,g,h⟩,fun i hi => (s.cover i hi).symm,
    fun i hi q => s.maximal i hi q.symm⟩

lemma Shape.moved (s : Shape d a R x z) (o : Inside d π R) :
    x ≠ z ∧ x ∉ high R ∧ z ∉ high R := by
  obtain ⟨y,xy,zy⟩ := s.shared
  refine ⟨fun h => s.xz (h ▸ o.refl _),?_,?_⟩
  · intro hm
    exact s.zx (((high_iff R _).mp hm _ xy) ▸ zy)
  · intro hm
    exact s.xz (((high_iff R _).mp hm _ zy) ▸ xy)

/-- Nach dem gezielten Weg muss der gewählte Punkt entweder eine
gemeinsame untere Schranke liefern oder beim zweiten Durchgang alle
Punkte mitnehmen. -/
theorem alternative (s : Shape d a R x z) (o : Inside d π R) (ha : Aperiodic d)
    (h : List (Fin k)) (into : ∀ i, OnImage d a (act d h i)) (target : R z (act d h x)) :
    R z (act d h z) ∨ Reset d (([a] ++ h) ++ h) := by
  by_cases ok : R z (act d h z)
  · exact .inl ok
  have xh := (s.cover _ (into z)).resolve_right ok
  obtain ⟨y,xy,zy⟩ := s.shared
  have xy' := stable_act o.stable h xy
  have zy' := stable_act o.stable h zy
  have diff : z ≠ act d h x := by
    intro e
    by_cases same : x = act d h z
    · exact no_exchange ha x z (s.moved o).1 h e.symm same.symm
    have eq := s.maximal _ (into z) (.inl ⟨xh,same⟩) _ (into y) zy'
    exact ok (by rwa [← e,eq] at xy')
  have top := s.maximal _ (into x) (.inr ⟨target,diff⟩)
  have eq := top _ (into y) xy'
  rw [eq] at zy'
  have xx := o.trans _ _ _ xh zy'
  have xx' := top _ (into _) (stable_act o.stable h xx)
  have zx' := top _ (into _) (stable_act o.stable h xh)
  refine .inr ⟨act d h x,?_⟩
  intro i
  rw [append_act,append_act]
  apply top _ (into _)
  rcases s.cover (d i a) ⟨i,rfl⟩ with r | r
  · have hy := stable_act o.stable h (stable_act o.stable h r)
    rwa [xx'] at hy
  · have hy := stable_act o.stable h (stable_act o.stable h r)
    rwa [zx'] at hy

lemma targets_cover (s : Shape d a R x z) :
    (high (rev R)).card ≤ (targets d a R x).card + (targets d a R z).card := by
  have sub : high (rev R) ⊆ targets d a R x ∪ targets d a R z := by
    intro i hi
    apply mem_union.mpr
    rcases s.cover _ (show OnImage d a (d i a) from ⟨i,rfl⟩) with h | h
    · exact .inl ((targets_iff _ _ _ _ _).mpr ⟨hi,h⟩)
    · exact .inr ((targets_iff _ _ _ _ _).mpr ⟨hi,h⟩)
  exact le_trans (card_le_card sub) (card_union_le _ _)

lemma hit_cost (s : Shape d a R x z) (o : Inside d π R)
    (hs : Strong d) (ha : Aperiodic d) (ne : (targets d a R z).Nonempty)
    (u : List (Fin k)) (hit : act d u z ∈ high R)
    (pay : (high (rev R)).card - (targets d a R z).card + u.length + 3 ≤ n)
    (twicePay : 2 * ((high (rev R)).card - (targets d a R z).card) + 4 ≤ n) :
    Short d := by
  obtain ⟨v,hv,toZ⟩ := route_low o hs a x z ne
  let h := v ++ [a]
  have len : h.length = v.length + 1 := by simp [h]
  have into (i) : OnImage d a (act d h i) := by
    unfold h
    rw [append_act]
    exact ⟨_,rfl⟩
  rcases alternative s o ha h into toZ with good | done
  · have lower (i) : R z (act d h (d i a)) := by
      rcases s.cover (d i a) ⟨i,rfl⟩ with e | e
      · exact o.trans _ _ _ toZ (stable_act o.stable h e)
      · exact o.trans _ _ _ good (stable_act o.stable h e)
    refine ⟨([a] ++ h) ++ u,by simp only [List.length_append,List.length_singleton]; omega,
      act d u z,?_⟩
    intro i
    rw [append_act,append_act]
    exact (high_iff _ _).mp hit _ (stable_act o.stable u (lower i))
  · exact ⟨([a] ++ h) ++ h,by simp only [List.length_append,List.length_singleton]; omega,done⟩

lemma bigger (s : Shape d a R x z) (o : Inside d π R) (hs : Strong d) (ha : Aperiodic d)
    (large : 4 ≤ (high (rev R)).card) (orient : (high (rev R)).card ≤ (high R).card)
    (space : (high (rev R)).card + (high R).card ≤ n)
    (gt : (targets d a R x).card < (targets d a R z).card) : Short d := by
  have := targets_cover s
  obtain ⟨u,hu,hit⟩ := route hs z (high R) (card_pos.mp (by omega))
  exact hit_cost s o hs ha (card_pos.mp (by omega)) u hit (by omega) (by omega)

/-- Hauptsatz für Bilder beliebiger Größe mit zwei unteren Ankern.
Der Fall gleich großer Zielmengen verwendet beide möglichen Startpunkte. -/
theorem short_reset (s : Shape d a R x z) (o : Inside d π R)
    (hs : Strong d) (ha : Aperiodic d)
    (large : 4 ≤ (high (rev R)).card) (orient : (high (rev R)).card ≤ (high R).card)
    (space : (high (rev R)).card + (high R).card ≤ n) : Short d := by
  rcases lt_trichotomy (targets d a R x).card (targets d a R z).card with lt | eq | gt
  · exact bigger s o hs ha large orient space lt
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
  · exact bigger s.symm o hs ha large orient space gt

end ZweiUnten

