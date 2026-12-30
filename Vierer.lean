import Atomordnung

/-!
Der Vierpunktsatz zu Volkov B2. Die Präordnung und der Buchstabe dürfen
voneinander abhängen. Beweis und Einordnung der Vorarbeiten in Vierer.md.
-/

namespace Vierer
open Bildpaar Atomordnung Finset
variable {n k c : ℕ} {d : Aut n k} {E R : Fin n → Fin n → Prop}

def ForkFree (R : Fin n → Fin n → Prop) (P : Fin n → Prop) : Prop :=
  ∀ x z y w, P x → P z → P y → P w → R x y → R z y → R z w →
    R x z ∨ R z x ∨ R y w ∨ R w y

def Criterion (d : Aut n k) : Prop :=
  ∀ R : Fin n → Fin n → Prop, (∀ x, R x x) →
    (∀ x y z, R x y → R y z → R x z) → Stable d R →
    ∃ a : Fin k, ForkFree R (OnImage d a)

/-- Ist kein entsprechendes Vierertupel vorhanden, so besitzt jede
nichtleere zusammenhängende Menge ein kleinstes oder größtes Element. -/
theorem end_exists (he : Equivalence E) (o : Ordered d E R)
    (P : Fin n → Prop) (ne : ∃ x, P x) (j : Joined R P) (ff : ForkFree R P) :
    (∃ x, P x ∧ ∀ t, P t → R x t) ∨ (∃ y, P y ∧ ∀ t, P t → R t y) := by
  let L (x) := P x ∧ ∀ t, P t → R t x → t = x
  let H (y) := P y ∧ ∀ t, P t → R y t → t = y
  have above (x) (hx : P x) : ∃ y, H y ∧ R x y := by
    obtain ⟨y,hy,r,m⟩ := extremum R o.refl o.anti o.trans P x hx
    exact ⟨y,⟨hy,m⟩,r⟩
  have below (x) (hx : P x) : ∃ z, L z ∧ R z x := by
    have rev := o.dual he
    obtain ⟨z,hz,r,m⟩ := extremum (fun i j => R j i) rev.refl rev.anti rev.trans P x hx
    exact ⟨z,⟨hz,m⟩,r⟩
  by_cases many : ∃ y, H y ∧ ∃ x z, L x ∧ L z ∧ x ≠ z ∧ R x y ∧ R z y
  · obtain ⟨y,hy,x,z,hx,hz,xz,xy,zy⟩ := many
    have closed (b w) (hb : P b) (hw : P w) (bw : R b w) : R b y ↔ R w y := by
      refine ⟨?_,o.trans _ _ _ bw⟩
      intro by'
      obtain ⟨t,ht,tb⟩ := below b hb
      have alt : ∃ s, L s ∧ R s y ∧ s ≠ t := by
        by_cases e : x = t
        · exact ⟨z,hz,zy,e ▸ xz.symm⟩
        · exact ⟨x,hx,xy,e⟩
      obtain ⟨s,hs,sy,st⟩ := alt
      rcases ff s t y w hs.1 ht.1 hy.1 hw sy
          (o.trans _ _ _ tb by') (o.trans _ _ _ tb bw) with r | r | r | r
      · exact (st (ht.2 _ hs.1 r)).elim
      · exact (st (hs.2 _ ht.1 r).symm).elim
      · rw [hy.2 _ hw r]
        exact o.refl _
      · exact r
    exact .inr ⟨y,hy.1,fun t ht => (j (fun b => R b y) closed y t hy.1 ht).mp (o.refl _)⟩
  obtain ⟨b,hb⟩ := ne
  obtain ⟨x,hx,_⟩ := below b hb
  have closed (t s) (ht : P t) (hs : P s) (ts : R t s) : R x t ↔ R x s := by
    refine ⟨fun h => o.trans _ _ _ h ts,?_⟩
    intro xs
    obtain ⟨y,hy,sy⟩ := above s hs
    obtain ⟨z,hz,zt⟩ := below t ht
    have eq : x = z := by
      by_contra xz
      exact many ⟨y,hy,x,z,hx,hz,xz,o.trans _ _ _ xs sy,
        o.trans _ _ _ zt (o.trans _ _ _ ts sy)⟩
    rwa [eq]
  exact .inl ⟨x,hx.1,fun t ht => (j (R x) closed x t hx.1 ht).mp (o.refl _)⟩

/-- Der Quotient erbt starken Zusammenhang und Aperiodizität. -/
theorem quotient_action (hs : Strong d) (ha : Aperiodic d) (π : Fin n → Fin c)
    (onto : Function.Surjective π)
    (hom : ∀ a x y, π x = π y → π (d x a) = π (d y a)) :
    ∃ e : Aut c k, Strong e ∧ Aperiodic e ∧
      ∀ w x, π (act d w x) = act e w (π x) := by
  classical
  choose r hr using onto
  let e : Aut c k := fun i a => π (d (r i) a)
  have step (x a) : π (d x a) = e (π x) a := hom a _ _ (hr (π x)).symm
  have run (w : List (Fin k)) (x) : π (act d w x) = act e w (π x) := by
    induction w generalizing x with
    | nil => rfl
    | cons a w ih =>
      change π (act d w (d x a)) = act e w (e (π x) a)
      rw [ih,step]
  refine ⟨e,?_,?_,run⟩
  · intro i j
    obtain ⟨w,hw⟩ := hs (r i) (r j)
    exact ⟨w, by rw [← hr i, ← run, hw, hr]⟩
  · intro w
    have power (j : ℕ) (x) : π ((act d w)^[j] x) = (act e w)^[j] (π x) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', run, ih]
    obtain ⟨j,hj⟩ := ha w
    refine ⟨j,?_⟩
    funext i
    rw [← hr i,← power,← power,hj]

theorem quotient_criterion (good : Criterion d) (π : Fin n → Fin c)
    (onto : Function.Surjective π) (e : Aut c k)
    (run : ∀ w x, π (act d w x) = act e w (π x)) : Criterion e := by
  intro T rr tr st
  have step (a x) : π (d x a) = e (π x) a := run [a] x
  let R (x y) := T (π x) (π y)
  have sr : Stable d R := by
    intro a x y h
    change T (π (d x a)) (π (d y a))
    rw [step,step]
    exact st _ _ _ h
  obtain ⟨a,ff⟩ := good R (fun x => rr _) (fun _ _ _ => tr _ _ _) sr
  have lift (i) (hi : OnImage e a i) : ∃ x, OnImage d a x ∧ π x = i := by
    obtain ⟨j,rfl⟩ := hi
    obtain ⟨x,rfl⟩ := onto j
    exact ⟨d x a,⟨x,rfl⟩,step _ _⟩
  refine ⟨a,?_⟩
  intro i j l m hi hj hl hm
  obtain ⟨x,hx,rfl⟩ := lift i hi
  obtain ⟨z,hz,rfl⟩ := lift j hj
  obtain ⟨y,hy,rfl⟩ := lift l hl
  obtain ⟨w,hw,rfl⟩ := lift m hm
  exact ff _ _ _ _ hx hz hy hw

/-- Ein kurzer Quotientenreset und eine gemeinsame untere Schranke
nach höchstens einem weiteren Buchstaben genügen. -/
theorem finish_below (hs : Strong d) (he : Equivalence E) (o : Ordered d E R)
    (π : Fin n → Fin c) (onto : Function.Surjective π)
    (classes : ∀ x y, π x = π y ↔ E x y)
    (u : List (Fin k)) (b : Fin n) (cost : u.length ≤ c - 1)
    (land : ∀ x, E b (act d u x)) (v : List (Fin k)) (short : v.length ≤ 1)
    (z : Fin n) (below : ∀ x, E b x → R z (act d v x)) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset d w := by
  have hc : 0 < c := Fin.pos (π b)
  obtain ⟨T,num,maximal,top⟩ := extrema_count π onto R o.refl o.anti o.trans
    (fun x y h => (classes _ _).mpr (o.sub _ _ h))
  by_cases small : T.card ≤ c
  · obtain ⟨g,good⟩ := top small (π b)
    have rev := o.dual he
    obtain ⟨S,lower,minimal,_⟩ := extrema_count π onto (fun i j => R j i)
      rev.refl rev.anti rev.trans
      (fun x y h => (classes _ _).mpr (rev.sub _ _ h))
    obtain ⟨t,ht,hit⟩ := route hs g S (card_pos.mp (by omega))
    refine ⟨u ++ t, by rw [List.length_append]; omega, act d t g,?_⟩
    intro x
    rw [append_act]
    exact minimal _ hit _ (stable_act o.stable t
      (good _ ((classes _ _).mpr (he.symm (land x)))))
  obtain ⟨t,ht,hit⟩ := route hs z T (card_pos.mp (by omega))
  refine ⟨(u ++ v) ++ t,by simp only [List.length_append]; omega,act d t z,?_⟩
  intro x
  rw [append_act,append_act]
  exact maximal _ hit _ (stable_act o.stable t (below _ (land x)))

/-- Hauptsatz für die Präordnungsbedingung. -/
theorem short_reset (d : Aut n k) (hn : 1 ≤ n) (hs : Strong d) (ha : Aperiodic d)
    (good : Criterion d) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset d w := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n = 1
    · subst n
      refine ⟨[],by simp,⟨0,by omega⟩,fun x => ?_⟩
      exact Subsingleton.elim _ _
    obtain ⟨E,atom⟩ := atom_exists d (by omega)
    obtain ⟨c,π,less,onto,classes⟩ := number_blocks atom.1 atom.2.2.1
    have hom (a x y) (h : π x = π y) : π (d x a) = π (d y a) :=
      (classes _ _).mpr (atom.2.1 a _ _ ((classes _ _).mp h))
    obtain ⟨e,es,ea,run⟩ := quotient_action hs ha π onto hom
    have pos : 1 ≤ c := Fin.pos (π ⟨0,hn⟩)
    obtain ⟨u,cost,i,one⟩ := ih c less e pos es ea (quotient_criterion good π onto e run)
    obtain ⟨b,rfl⟩ := onto i
    have land (x) : E b (act d u x) := (classes _ _).mp ((run u x).trans (one (π x))).symm
    obtain ⟨R,o⟩ := order_exists ha atom
    obtain ⟨a,ff⟩ := good R o.refl o.trans o.stable
    let P (y) := ∃ x, E b x ∧ act d [a] x = y
    have con : Joined R P := image_joined o _ (block_joined atom o b) [a]
    have sub (x) (h : P x) : OnImage d a x := by
      obtain ⟨i,_,e⟩ := h
      exact ⟨i,e⟩
    have subff : ForkFree R P := fun x z y w hx hz hy hw =>
      ff _ _ _ _ (sub _ hx) (sub _ hz) (sub _ hy) (sub _ hw)
    rcases end_exists atom.1 o P ⟨_,b,atom.1.refl b,rfl⟩ con subff with
      ⟨z,_,hl⟩ | ⟨z,_,hu⟩
    · exact finish_below hs atom.1 o π onto classes u b cost land [a] (by simp) z
        (fun x hx => hl _ ⟨x,hx,rfl⟩)
    · exact finish_below hs atom.1 (o.dual atom.1) π onto classes u b cost land [a]
        (by simp) z (fun x hx => hu _ ⟨x,hx,rfl⟩)

/-- Die vier Punkte sind paarweise verschieden. -/
def Four (x z y w : Fin n) : Prop :=
  x ≠ z ∧ x ≠ y ∧ x ≠ w ∧ z ≠ y ∧ z ≠ w ∧ y ≠ w

def Steers (d : Aut n k) (x z y : Fin n) : Prop :=
  ∃ v, act d v x = x ∧ act d v z = z ∧ (act d v y = x ∨ act d v y = z)

def Local (d : Aut n k) (a : Fin k) : Prop :=
  ∀ x z y w, OnImage d a x → OnImage d a z → OnImage d a y → OnImage d a w →
    Four x z y w → Steers d x z y ∨ Steers d y w z

theorem criterion_of_local (a : Fin k) (loc : Local d a) : Criterion d := by
  intro T rr tr st
  refine ⟨a,?_⟩
  intro x z y w hx hz hy hw xy zy zw
  by_contra! h
  obtain ⟨nxz,nzx,nyw,nwy⟩ := h
  have four : Four x z y w := by
    refine ⟨fun e => nxz (e ▸ rr _),?_,?_,?_,?_,?_⟩
    · intro e
      exact nzx (e.symm ▸ zy)
    · intro e
      exact nzx (e.symm ▸ zw)
    · intro e
      exact nxz (e.symm ▸ xy)
    · intro e
      exact nwy (e ▸ zy)
    · intro e
      exact nyw (e ▸ rr _)
  rcases loc x z y w hx hz hy hw four with ⟨v,vx,vz,vy⟩ | ⟨v,vy,vw,vz⟩
  · rcases vy with vy | vy
    · exact nzx (by simpa only [vz,vy] using stable_act st v zy)
    · exact nxz (by simpa only [vx,vy] using stable_act st v xy)
  · rcases vz with vz | vz
    · exact nyw (by simpa only [vz,vw] using stable_act st v zw)
    · exact nwy (by simpa only [vz,vy] using stable_act st v zy)

/-- Zur lokalen Aufgabe darf die Wahl des festgehaltenen Paars von
allen vier Bildpunkten abhängen. -/
theorem local_reset (d : Aut n k) (hn : 1 ≤ n) (hs : Strong d) (ha : Aperiodic d)
    (a : Fin k) (loc : Local d a) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset d w :=
  short_reset d hn hs ha (criterion_of_local a loc)

def Pair (d : Aut n k) (x z : Fin n) : Prop :=
  ∃ t, act d t x = x ∧ act d t z = z ∧ ∀ i, act d t i = x ∨ act d t i = z

/-- Zwei disjunkte fehlende Retraktionen sind ausgeschlossen. -/
theorem pair_reset (d : Aut n k) (hn : 1 ≤ n) (hs : Strong d) (ha : Aperiodic d)
    (a : Fin k) (cover : ∀ x z y w, OnImage d a x → OnImage d a z →
      OnImage d a y → OnImage d a w → Four x z y w → Pair d x z ∨ Pair d y w) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset d w := by
  apply local_reset d hn hs ha a
  intro x z y w hx hz hy hw h
  rcases cover _ _ _ _ hx hz hy hw h with ⟨v,hx,hz,all⟩ | ⟨v,hy,hw,all⟩
  · exact .inl ⟨v,hx,hz,all y⟩
  · exact .inr ⟨v,hy,hw,all z⟩

/-- Keine Größenannahme an n über die Nichtleere hinaus. -/
theorem rank_three (d : Aut n k) (hn : 1 ≤ n) (hs : Strong d) (ha : Aperiodic d)
    (a : Fin k) (small : (univ.image (fun i => d i a)).card ≤ 3) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset d w := by
  apply local_reset d hn hs ha a
  rintro x z y w hx hz hy hw ⟨xz,xy,xw,zy,zw,yw⟩
  let S := univ.image (fun i => d i a)
  have mem (i) (hi : OnImage d a i) : i ∈ S := by
    obtain ⟨j,rfl⟩ := hi
    exact mem_image_of_mem _ (mem_univ j)
  have sub : ({x,z,y,w} : Finset (Fin n)) ⊆ S := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact mem _ hx
    · exact mem _ hz
    · exact mem _ hy
    · exact mem _ hw
  have large : ({x,z,y,w} : Finset (Fin n)).card = 4 := by
    simp [xz,xy,xw,zy,zw,yw]
  have h := le_trans (card_le_card sub) small
  omega

end Vierer

