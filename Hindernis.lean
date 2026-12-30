import Vierer

/-!
Reduktion eines kleinsten Gegenbeispiels zu Volkov B2. Die Mengenabschätzung
zählt Blöcke, deren Bilder in einer frei wählbaren Richtung beschränkt
werden können. Literatur und Papierbeweis in Hindernis.md.
-/

namespace Hindernis
open Bildpaar Atomordnung Finset
variable {n k c l : ℕ} {d : Aut n k} {E R : Fin n → Fin n → Prop}
  {π : Fin n → Fin c}

def Short (d : Aut n k) : Prop :=
  ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset d w

structure Failure (d : Aut n k) : Prop where
  pos : 1 ≤ n
  strong : Strong d
  ap : Aperiodic d
  bad : ¬ Short d

structure Minimal (d : Aut n k) : Prop extends Failure d where
  smaller : ∀ {m j : ℕ} (e : Aut m j), m < n → 1 ≤ m → Strong e → Aperiodic e → Short e

theorem smallest (f : Failure d) :
    ∃ m j, ∃ e : Aut m j, Minimal e := by
  classical
  let P (m : ℕ) := ∃ j, ∃ e : Aut m j, Failure e
  have someP : ∃ m, P m := ⟨n,k,d,f⟩
  obtain ⟨j,e,h⟩ := Nat.find_spec someP
  refine ⟨_,j,e,h,?_⟩
  intro r s g lt pos hs ha
  by_contra bad
  exact Nat.find_min someP lt ⟨s,g,pos,hs,ha,bad⟩

lemma Failure.size (f : Failure d) : 2 ≤ n := by
  have := f.pos
  by_contra h
  have e : n = 1 := by omega
  subst n
  exact f.bad ⟨[],by simp,⟨0,by omega⟩,fun _ => Subsingleton.elim _ _⟩

/-- Die hier verwendeten Daten eines echten Quotienten. -/
structure Blocks (d : Aut n k) (E : Fin n → Fin n → Prop) (π : Fin n → Fin c) : Prop where
  eqv : Equivalence E
  stable : Stable d E
  onto : Function.Surjective π
  cls : ∀ x y, π x = π y ↔ E x y
  land : ∃ u : List (Fin k), u.length ≤ c - 1 ∧ ∃ i, ∀ x, π (act d u x) = i
  go : ∀ i (G : Finset (Fin c)), G.Nonempty →
    ∃ v : List (Fin k), v.length + G.card ≤ c ∧
      ∃ j ∈ G, ∀ x, π x = i → π (act d v x) = j

theorem blocks (f : Minimal d) (he : Equivalence E) (se : Stable d E)
    (ne : ∃ x y, E x y ∧ x ≠ y) : ∃ c, ∃ π : Fin n → Fin c, Blocks d E π := by
  obtain ⟨c,π,less,onto,cls⟩ := number_blocks he ne
  have hom (a x y) (h : π x = π y) : π (d x a) = π (d y a) :=
    (cls _ _).mpr (se a _ _ ((cls _ _).mp h))
  obtain ⟨e,es,ea,run⟩ := Vierer.quotient_action f.strong f.ap π onto hom
  have pos : 1 ≤ c := Fin.pos (π ⟨0,f.pos⟩)
  obtain ⟨u,cost,i,one⟩ := f.smaller e less pos es ea
  refine ⟨c,π,he,se,onto,cls,⟨u,cost,i,fun x => (run u x).trans (one (π x))⟩,?_⟩
  intro j G hG
  obtain ⟨v,len,hit⟩ := route es j G hG
  exact ⟨v,len,_,hit,fun x hx => by rw [run,hx]⟩

lemma Blocks.expensive (p : Blocks d E π) (f : Failure d)
    (G : Finset (Fin c)) (ne : G.Nonempty) (t L : ℕ)
    (can : ∀ i ∈ G, ∃ w : List (Fin k), w.length + L ≤ t + n ∧
      ∃ z, ∀ x, π x = i → act d w x = z) :
    G.card + L + 1 ≤ 2*c + t := by
  obtain ⟨u,hu,i,one⟩ := p.land
  obtain ⟨v,hv,j,hj,toJ⟩ := p.go i G ne
  obtain ⟨w,hw,z,finish⟩ := can j hj
  have pos := Fin.pos i
  by_contra h
  apply f.bad
  refine ⟨(u ++ v) ++ w,by simp only [List.length_append]; omega,z,?_⟩
  intro x
  rw [append_act,append_act]
  exact finish _ (toJ _ (one x))

/-- Diese Struktur erlaubt auch die Gleichheitsordnung. -/
structure Inside (d : Aut n k) (π : Fin n → Fin c) (R : Fin n → Fin n → Prop) : Prop where
  refl : ∀ x, R x x
  anti : ∀ x y, R x y → R y x → x = y
  trans : ∀ x y z, R x y → R y z → R x z
  stable : Stable d R
  same : ∀ x y, R x y → π x = π y

abbrev rev (R : Fin n → Fin n → Prop) := fun x y => R y x

lemma Inside.dual (o : Inside d π R) : Inside d π (rev R) :=
  ⟨o.refl,fun _ _ h g => o.anti _ _ g h,fun _ _ _ h g => o.trans _ _ _ g h,
    fun a x y => o.stable a y x,fun _ _ h => (o.same _ _ h).symm⟩

lemma Blocks.inside (p : Blocks d E π) (o : Ordered d E R) : Inside d π R :=
  ⟨o.refl,o.anti,o.trans,o.stable,fun _ _ h => (p.cls _ _).mpr (o.sub _ _ h)⟩

noncomputable def high (R : Fin n → Fin n → Prop) : Finset (Fin n) := by
  classical
  exact univ.filter fun x => ∀ y, R x y → y = x

noncomputable def tops (π : Fin n → Fin c) (R : Fin n → Fin n → Prop) : Finset (Fin c) := by
  classical
  exact univ.filter fun i => ∃ z, ∀ x, π x = i → R x z

lemma high_iff (R : Fin n → Fin n → Prop) (x) : x ∈ high R ↔ ∀ y, R x y → y = x := by
  classical
  simp [high]

lemma tops_iff (π : Fin n → Fin c) (R : Fin n → Fin n → Prop) (i) :
    i ∈ tops π R ↔ ∃ z, ∀ x, π x = i → R x z := by
  classical
  simp [tops]

lemma Inside.above (o : Inside d π R) (x : Fin n) : ∃ y ∈ high R, R x y := by
  obtain ⟨y,_,r,h⟩ := extremum R o.refl o.anti o.trans (fun _ => True) x trivial
  exact ⟨y,(high_iff _ _).mpr fun z => h z trivial,r⟩

/-- Zähle pro Block einen Maximalpunkt. Die Blöcke ohne größtes
Element besitzen je einen weiteren, ohne Doppelnutzung. -/
theorem budget (p : Blocks d E π) (o : Inside d π R) :
    2*c ≤ (high R).card + (tops π R).card := by
  classical
  have each (i) : ∃ y ∈ high R, π y = i := by
    obtain ⟨x,rfl⟩ := p.onto i
    obtain ⟨y,hy,r⟩ := o.above x
    exact ⟨y,hy,(o.same _ _ r).symm⟩
  choose r hr pr using each
  let F := univ.image r
  have inc : F ⊆ high R := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hr i
  have inj : Function.Injective r := Function.LeftInverse.injective pr
  have count : F.card = c := by
    change (univ.image r).card = c
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have sub : (tops π R)ᶜ ⊆ ((high R) \ F).image π := by
    intro i hi
    have missing : ∃ x, π x = i ∧ ¬ R x (r i) := by
      by_contra! h
      exact mem_compl.mp hi ((tops_iff _ _ _).mpr ⟨r i,h⟩)
    obtain ⟨x,hx,bad⟩ := missing
    obtain ⟨y,hy,hxy⟩ := o.above x
    have py := (o.same _ _ hxy).symm.trans hx
    have fresh : y ∉ F := by
      intro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      have e : j = i := (pr _).symm.trans py
      exact bad (e ▸ hxy)
    exact mem_image.mpr ⟨y,mem_sdiff.mpr ⟨hy,fresh⟩,py⟩
  have le := le_trans (card_le_card sub) card_image_le
  rw [card_compl,Fintype.card_fin,card_sdiff_of_subset inc,count] at le
  have low := card_le_card inc
  omega

lemma Inside.send_top (o : Inside d π R) (hs : Strong d) (z : Fin n) :
    ∃ v, v.length + (high (rev R)).card ≤ n ∧ ∀ x, R x z → act d v x = act d v z := by
  obtain ⟨m,hm,_⟩ := o.dual.above z
  obtain ⟨v,hv,hit⟩ := route hs z (high (rev R)) ⟨m,hm⟩
  exact ⟨v,hv,fun x r => (high_iff (rev R) _).mp hit _ (stable_act o.stable v r)⟩

lemma no_more_tops (p : Blocks d E π) (o : Inside d π R) (f : Failure d)
    (h : (tops π R).Nonempty) : (tops π R).card < (tops π (rev R)).card := by
  have can (i) (hi : i ∈ tops π R) : ∃ w : List (Fin k),
      w.length + (high (rev R)).card ≤ 0 + n ∧ ∃ z, ∀ x, π x = i → act d w x = z := by
    obtain ⟨z,top⟩ := (tops_iff _ _ _).mp hi
    obtain ⟨v,hv,all⟩ := o.send_top f.strong z
    exact ⟨v,by omega,_,fun x hx => all x (top x hx)⟩
  have := p.expensive f _ h _ _ can
  have := budget p o.dual
  omega

theorem no_tops (p : Blocks d E π) (o : Inside d π R) (f : Failure d) :
    tops π R = ∅ := by
  by_contra h
  have a := no_more_tops p o f (nonempty_iff_ne_empty.mpr h)
  have ne : (tops π (rev R)).Nonempty := card_pos.mp (by omega)
  have b : (tops π (rev R)).card < (tops π R).card := no_more_tops p o.dual f ne
  omega

theorem twice (p : Blocks d E π) (o : Inside d π R) (f : Failure d) :
    2*c ≤ (high R).card := by
  have h := budget p o
  rw [no_tops p o f,card_empty] at h
  omega

def Ground (d : Aut n k) (π : Fin n → Fin c) (R : Fin n → Fin n → Prop)
    (i : Fin c) (t : ℕ) : Prop :=
  ∃ v : List (Fin k), v.length ≤ t ∧
    ((∃ z, ∀ x, π x = i → R (act d v x) z) ∨ (∃ z, ∀ x, π x = i → R z (act d v x)))

/-- Hauptabschätzung. Jede Richtung darf pro Zielblock frei gewählt werden. -/
theorem scarce (p : Blocks d E π) (o : Inside d π R) (f : Failure d)
    (G : Finset (Fin c)) (ne : G.Nonempty) (t : ℕ) (g : ∀ i ∈ G, Ground d π R i t) :
    G.card + min (high R).card (high (rev R)).card + 1 ≤ 2*c + t := by
  apply p.expensive f G ne t
  intro i hi
  rcases g i hi with ⟨v,hv,⟨z,hz⟩ | ⟨z,hz⟩⟩
  · obtain ⟨w,hw,all⟩ := o.send_top f.strong z
    refine ⟨v ++ w,by rw [List.length_append]; omega,act d w z,?_⟩
    intro x hx
    rw [append_act]
    exact all _ (hz x hx)
  · obtain ⟨w,hw,all⟩ := o.dual.send_top f.strong z
    change w.length + (high R).card ≤ n at hw
    refine ⟨v ++ w,by rw [List.length_append]; omega,act d w z,?_⟩
    intro x hx
    rw [append_act]
    exact all _ (hz x hx)

theorem no_letter (p : Blocks d E π) (o : Inside d π R) (f : Failure d)
    (i : Fin c) : ¬ Ground d π R i 1 := by
  intro hit
  have h := scarce p o f {i} (singleton_nonempty _) 1 (by simpa using hit)
  rw [card_singleton] at h
  have := twice p o f
  have := twice p o.dual f
  omega

lemma equal_inside (d : Aut n k) (π : Fin n → Fin c) : Inside d π Eq :=
  ⟨fun _ => rfl,fun _ _ h _ => h,fun _ _ _ h g => h.trans g,
    fun a _ _ h => congrArg (fun x => d x a) h,fun _ _ h => congrArg π h⟩

theorem Blocks.no_singleton (p : Blocks d E π) (f : Failure d) (x : Fin n) :
    ∃ y, E x y ∧ x ≠ y := by
  by_contra! h
  have mem : π x ∈ tops π Eq := (tops_iff _ _ _).mpr
    ⟨x,fun y hy => (h y ((p.cls x y).mp hy.symm)).symm⟩
  rw [no_tops p (equal_inside d π) f] at mem
  exact notMem_empty _ mem

theorem Blocks.few (p : Blocks d E π) (f : Failure d) : 2*c ≤ n := by
  have le := le_trans (twice p (equal_inside d π) f) (card_le_univ _)
  rwa [Fintype.card_fin] at le

theorem Blocks.separate (p : Blocks d E π) (f : Failure d)
    (v : List (Fin k)) (len : v.length ≤ n - c) :
    ∃ x y, E x y ∧ act d v x ≠ act d v y := by
  by_contra! same
  obtain ⟨u,hu,i,one⟩ := p.land
  obtain ⟨x,hx⟩ := p.onto i
  have pos := Fin.pos i
  have := p.few f
  apply f.bad
  refine ⟨u ++ v,by rw [List.length_append]; omega,act d v x,?_⟩
  intro y
  rw [append_act]
  exact same _ _ ((p.cls _ _).mp ((one y).trans hx.symm))

/-- Ein Atom liegt unter jeder nichttrivialen Kongruenz. -/
theorem monolith (f : Minimal d) (atom : Atom d E)
    (D : Fin n → Fin n → Prop) (hd : Equivalence D) (sd : Stable d D)
    (ne : ∃ x y, D x y ∧ x ≠ y) : ∀ x y, E x y → D x y := by
  obtain ⟨he,se,large,least⟩ := atom
  obtain ⟨c,π,p⟩ := blocks f he se large
  obtain ⟨l,ρ,r⟩ := blocks f hd sd ne
  obtain ⟨v,hv,i,one⟩ := r.land
  have := p.few f.toFailure
  have := r.few f.toFailure
  obtain ⟨x,y,hxy,diff⟩ := p.separate f.toFailure v (by omega)
  let F (i j) := E i j ∧ D i j
  have ef : Equivalence F := ⟨fun _ => ⟨he.refl _,hd.refl _⟩,
    fun h => ⟨he.symm h.1,hd.symm h.2⟩,fun h g => ⟨he.trans h.1 g.1,hd.trans h.2 g.2⟩⟩
  have sf : Stable d F := fun a _ _ h => ⟨se a _ _ h.1,sd a _ _ h.2⟩
  intro a b ab
  by_contra notD
  exact diff (least F ef sf (fun _ _ h => h.1) ⟨a,b,ab,fun h => notD h.2⟩ _ _
    ⟨stable_act se v hxy,(r.cls _ _).mp ((one x).trans (one y).symm)⟩)

theorem one_atom (f : Minimal d) : ∃! E, Atom d E := by
  obtain ⟨E,h⟩ := atom_exists d f.toFailure.size
  refine ⟨E,h,?_⟩
  intro D g
  funext x y
  exact propext ⟨monolith f g E h.1 h.2.1 h.2.2.1 _ _,
    monolith f h D g.1 g.2.1 g.2.2.1 _ _⟩

/-- In jedem Block eines Atoms enthält jedes Buchstabenbild ein
Vierertupel mit drei Vergleichen und zwei unvergleichbaren Paaren. -/
theorem forced_four (f : Failure d) (atom : Atom d E) (p : Blocks d E π)
    (o : Ordered d E R) (b : Fin n) (a : Fin k) :
    ¬ Vierer.ForkFree R (fun y => ∃ x, E b x ∧ act d [a] x = y) := by
  intro ff
  have con := image_joined o _ (block_joined atom o b) [a]
  apply no_letter p (p.inside o) f (π b)
  refine ⟨[a],by simp,?_⟩
  rcases Vierer.end_exists atom.1 o _ ⟨_,b,atom.1.refl b,rfl⟩ con ff with
    ⟨z,_,hl⟩ | ⟨z,_,hu⟩
  · exact .inr ⟨z,fun x hx => hl _ ⟨x,(p.cls _ _).mp hx.symm,rfl⟩⟩
  · exact .inl ⟨z,fun x hx => hu _ ⟨x,(p.cls _ _).mp hx.symm,rfl⟩⟩

/-- Das gemeinsame Bildpaar ist von jedem ungeordneten Paar erreichbar. -/
structure Terminal (d : Aut n k) (E : Fin n → Fin n → Prop) (p q : Fin n) : Prop where
  rel : E p q
  diff : p ≠ q
  retract : Vierer.Pair d p q
  reach : ∀ x y, x ≠ y → ∃ w, (act d w x = p ∧ act d w y = q) ∨
    (act d w x = q ∧ act d w y = p)

theorem terminal_pair (f : Minimal d) (atom : Atom d E) :
    ∃ p q, Terminal d E p q := by
  classical
  obtain ⟨c,π,b⟩ := blocks f atom.1 atom.2.1 atom.2.2.1
  let A (t : List (Fin k)) := univ.image (act d t)
  let good (t : List (Fin k)) :=
    (∀ x y, E (act d t x) (act d t y)) ∧ ∃ x y, E x y ∧ act d t x ≠ act d t y
  let P (j : ℕ) := ∃ t, good t ∧ (A t).card = j
  have someP : ∃ j, P j := by
    obtain ⟨u,hu,_,one⟩ := b.land
    have := b.few f.toFailure
    exact ⟨_,u,⟨fun x y => (b.cls _ _).mp ((one x).trans (one y).symm),
      b.separate f.toFailure u (by omega)⟩,rfl⟩
  obtain ⟨t,⟨all,⟨i,j,hij,ne⟩⟩,least⟩ := Nat.find_spec someP
  let S := A t
  let p := act d t i
  let q := act d t j
  have hp : p ∈ S := mem_image_of_mem _ (mem_univ i)
  have hq : q ∈ S := mem_image_of_mem _ (mem_univ j)
  have sep (x y) (xy : x ≠ y) : ∃ v, act d (v ++ t) x ≠ act d (v ++ t) y := by
    let D (l r) := ∀ v, act d (v ++ t) l = act d (v ++ t) r
    have hd : Equivalence D := ⟨fun _ _ => rfl,fun h v => (h v).symm,
      fun h g v => (h v).trans (g v)⟩
    have sd : Stable d D := fun a _ _ h v => h (a :: v)
    by_contra! h
    exact ne (monolith f atom D hd sd ⟨x,y,h,xy⟩ i j hij [])
  have ident (v) (move : act d (v ++ t) p ≠ act d (v ++ t) q) :
      ∀ z ∈ S, z = act d (v ++ t) z := by
    let F := act d (v ++ t)
    have closed (z) (_ : z ∈ S) : F z ∈ S := by
      unfold F
      rw [append_act]
      exact mem_image_of_mem _ (mem_univ _)
    have eq : S.image F = A (t ++ (v ++ t)) := by
      ext z
      simp only [A,S,F,mem_image,append_act,mem_univ,true_and]
      constructor
      · rintro ⟨_,⟨x,rfl⟩,rfl⟩
        exact ⟨x,rfl⟩
      · rintro ⟨x,rfl⟩
        exact ⟨_,⟨x,rfl⟩,rfl⟩
    have g : good (t ++ (v ++ t)) := by
      refine ⟨?_,i,j,hij,?_⟩
      · intro x y
        simp only [append_act]
        exact all _ _
      · rw [append_act,append_act d t (v ++ t) j]
        exact move
    have le : S.card ≤ (S.image F).card := by
      change (A t).card ≤ _
      rw [least]
      exact Nat.find_min' someP ⟨_,g,congrArg card eq.symm⟩
    have inj := card_image_iff.mp (le_antisymm (card_image_le (s := S) (f := F)) le)
    exact fixed_on f.ap _ S closed inj
  obtain ⟨u,dist⟩ := sep p q ne
  have pair (r) (hr : r ∈ S) : r = p ∨ r = q := by
    by_contra! other
    let D (x y) := ∀ v, (act d (v ++ t) x = r ↔ act d (v ++ t) y = r)
    have hd : Equivalence D := ⟨fun _ _ => Iff.rfl,fun h v => (h v).symm,
      fun h g v => (h v).trans (g v)⟩
    have sd : Stable d D := fun a _ _ h v => h (a :: v)
    have dpq : D p q := by
      intro v
      by_cases same : act d (v ++ t) p = act d (v ++ t) q
      · rw [same]
      · rw [← ident _ same p hp,← ident _ same q hq]
        exact iff_of_false other.1.symm other.2.symm
    have pr : E p r := by
      obtain ⟨x,_,rfl⟩ := mem_image.mp hr
      exact all i x
    have h := monolith f atom D hd sd ⟨p,q,dpq,ne⟩ _ _ pr u
    exact other.1 (((ident _ dist p hp).trans (h.mpr (ident _ dist r hr).symm)).symm)
  have either (w x) : act d (w ++ t) x = p ∨ act d (w ++ t) x = q := by
    rw [append_act]
    exact pair _ (mem_image_of_mem _ (mem_univ _))
  refine ⟨p,q,all _ _,ne,⟨u ++ t,(ident _ dist _ hp).symm,(ident _ dist _ hq).symm,
    either u⟩,?_⟩
  intro x y xy
  obtain ⟨v,hv⟩ := sep x y xy
  refine ⟨v ++ t,?_⟩
  rcases either v x with hx | hx <;> rcases either v y with hy | hy
  · exact (hv (hx.trans hy.symm)).elim
  · exact .inl ⟨hx,hy⟩
  · exact .inr ⟨hx,hy⟩
  · exact (hv (hx.trans hy.symm)).elim

def upperOrder (d : Aut n k) (p q : Fin n) (x y : Fin n) : Prop :=
  ∀ v, act d v x = q → act d v y = p → False

def lowerOrder (d : Aut n k) (p q : Fin n) (x y : Fin n) : Prop :=
  ∀ T : Fin n → Fin n → Prop, (∀ i, T i i) →
    (∀ i j l, T i j → T j l → T i l) → Stable d T → T p q → T x y

lemma no_exchange (ha : Aperiodic d) (p q : Fin n) (ne : p ≠ q) :
    upperOrder d p q p q := by
  intro v pq qp
  have separate (j : ℕ) (e : (act d v)^[j] p = (act d v)^[j] q) : False := by
    induction j with
    | zero => exact ne e
    | succ j ih =>
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,pq,qp] at e
      exact ih e.symm
  obtain ⟨j,hj⟩ := ha v
  have h := congrFun hj p
  rw [Function.iterate_succ_apply,pq] at h
  exact separate j h

variable {p q : Fin n}

/-- Die globale obere Ordnung ist durch die fehlende Rückwärtsrichtung
zum terminalen Paar bestimmt. -/
theorem Terminal.upper (t : Terminal d E p q) (ha : Aperiodic d) :
    Ordered d (fun _ _ => True) (upperOrder d p q) := by
  refine ⟨?_,?_,?_,?_,fun _ _ _ => trivial,p,q,no_exchange ha p q t.diff,t.diff⟩
  · intro x v xq xp
    exact t.diff (xp.symm.trans xq)
  · intro x y xy yx
    by_contra ne
    obtain ⟨v,⟨xp,yq⟩ | ⟨xq,yp⟩⟩ := t.reach x y ne
    · exact yx v yq xp
    · exact xy v xq yp
  · intro x y z xy yz v xq zp
    obtain ⟨u,up,uq,all⟩ := t.retract
    rcases all (act d v y) with l | l
    · exact xy (v ++ u) (by rw [append_act,xq,uq]) (by rwa [append_act])
    · exact yz (v ++ u) (by rwa [append_act]) (by rw [append_act,zp,up])
  · intro a x y xy v
    exact xy (a :: v)

theorem Terminal.lower (t : Terminal d E p q) (ha : Aperiodic d)
    (he : Equivalence E) (se : Stable d E) :
    Ordered d E (lowerOrder d p q) := by
  have u := t.upper ha
  have sub (x y) (h : lowerOrder d p q x y) : upperOrder d p q x y :=
    h _ u.refl u.trans u.stable (no_exchange ha _ _ t.diff)
  refine ⟨fun x _ rr _ _ _ => rr x,fun _ _ h g => u.anti _ _ (sub _ _ h) (sub _ _ g),
    ?_,?_,?_,p,q,fun _ _ _ _ pq => pq,t.diff⟩
  · intro i j l ij jl T rr tr st pq
    exact tr _ _ _ (ij T rr tr st pq) (jl T rr tr st pq)
  · intro a x y xy T rr tr st pq
    exact st _ _ _ (xy T rr tr st pq)
  · intro x y xy
    exact xy E he.refl (fun _ _ _ => he.trans) se t.rel

/-- Jede nichttriviale stabile Ordnung, auch mit blockübergreifenden
Vergleichen, liegt nach Wahl der Richtung zwischen den beiden Ordnungen. -/
theorem Terminal.interval (t : Terminal d E p q)
    (o : Ordered d (fun _ _ => True) R) :
    ∃ T : Fin n → Fin n → Prop, (T = R ∨ T = rev R) ∧
      (∀ x y, lowerOrder d p q x y → T x y) ∧
      (∀ x y, T x y → upperOrder d p q x y) := by
  obtain ⟨i,j,h,ne⟩ := o.nontriv
  obtain ⟨v,hit⟩ := t.reach i j ne
  have choose : ∃ T : Fin n → Fin n → Prop, (T = R ∨ T = rev R) ∧
      Ordered d (fun _ _ => True) T ∧ T p q := by
    have r := stable_act o.stable v h
    rcases hit with ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨R,.inl rfl,o,by rwa [a,b] at r⟩
    · have eq : Equivalence (fun _ _ : Fin n => True) :=
        ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩
      exact ⟨rev R,.inr rfl,o.dual eq,by change R q p; rwa [a,b] at r⟩
  obtain ⟨T,eq,hT,pq⟩ := choose
  refine ⟨T,eq,fun _ _ h => h _ hT.refl hT.trans hT.stable pq,?_⟩
  intro x y xy w xq yp
  have qp := stable_act hT.stable w xy
  rw [xq,yp] at qp
  exact t.diff (hT.anti _ _ pq qp)

/-- Jedes verschiedene Bild des geordneten terminalen Paars
besitzt seinerseits eine globale Retraktion. -/
theorem Terminal.images (t : Terminal d E p q) (ha : Aperiodic d)
    (w : List (Fin k)) (x y : Fin n) (px : act d w p = x)
    (qy : act d w q = y) (ne : x ≠ y) : Vierer.Pair d x y := by
  obtain ⟨v,hit⟩ := t.reach x y ne
  have a : act d v x = p ∧ act d v y = q := by
    rcases hit with h | ⟨xq,yp⟩
    · exact h
    · exact (no_exchange ha p q t.diff (w ++ v)
        (by rw [append_act,px,xq]) (by rw [append_act,qy,yp])).elim
  obtain ⟨r,rp,rq,all⟩ := t.retract
  refine ⟨(v ++ r) ++ w,by rw [append_act,append_act,a.1,rp,px],
    by rw [append_act,append_act,a.2,rq,qy],?_⟩
  intro z
  rw [append_act,append_act]
  rcases all (act d v z) with h | h
  · exact .inl (by rw [h,px])
  · exact .inr (by rw [h,qy])

theorem Terminal.of_retract (t : Terminal d E p q) (f : Minimal d) (atom : Atom d E)
    (x y : Fin n) (e : E x y) (ne : x ≠ y) (rt : Vierer.Pair d x y) :
    ∃ w, (act d w p = x ∧ act d w q = y) ∨ (act d w p = y ∧ act d w q = x) := by
  obtain ⟨r,rx,ry,all⟩ := rt
  let D (l s) := ∀ v, act d r (act d v l) = act d r (act d v s)
  have hd : Equivalence D := ⟨fun _ _ => rfl,fun h v => (h v).symm,
    fun h g v => (h v).trans (g v)⟩
  have sd : Stable d D := fun a _ _ h v => h (a :: v)
  have sep : ∃ v, act d r (act d v p) ≠ act d r (act d v q) := by
    by_contra! h
    exact ne (rx.symm.trans ((monolith f atom D hd sd ⟨p,q,h,t.diff⟩ _ _ e []).trans ry))
  obtain ⟨v,hv⟩ := sep
  refine ⟨v ++ r,?_⟩
  rw [append_act,append_act]
  rcases all (act d v p) with a | a <;> rcases all (act d v q) with b | b
  · exact (hv (a.trans b.symm)).elim
  · exact .inl ⟨a,b⟩
  · exact .inr ⟨a,b⟩
  · exact (hv (a.trans b.symm)).elim

end Hindernis

