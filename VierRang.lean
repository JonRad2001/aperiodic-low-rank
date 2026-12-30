import ZweiUnten
import OMAReductions.R_sync_aperiodic_strong_n_1_R1

/-!
Der Rang-vier-Satz und seine Präordnungsfassung zu Volkov B2.
Der Fall mit höchstens drei Minimalpunkten benutzt ausdrücklich den
veröffentlichten Satz connected_min_le_three von Qwert-ly, PR 353562.
Papierbeweis, stärkere Aussage und weitere Quellen in VierRang.md.
-/

namespace VierRang
open Bildpaar Atomordnung Hindernis ZweiUnten Finset
variable {n k c : ℕ} {d : Aut n k} {π : Fin n → Fin c}
  {E R : Fin n → Fin n → Prop} {a : Fin k} {x z : Fin n}

/-- Dieselbe Bedingung wie in ZweiUnten, formuliert für Präordnungen.
Maximalität ist modulo beidseitiger Vergleichbarkeit zu verstehen. -/
structure Flat (d : Aut n k) (a : Fin k) (R : Fin n → Fin n → Prop)
    (x z : Fin n) : Prop where
  xz : ¬ R x z
  zx : ¬ R z x
  shared : ∃ y, R x y ∧ R z y
  cover : ∀ i, OnImage d a i → R x i ∨ R z i
  maximal : ∀ i, OnImage d a i → ((R x i ∧ ¬ R i x) ∨ (R z i ∧ ¬ R i z)) →
    ∀ j, OnImage d a j → R i j → R j i

def Criterion (d : Aut n k) : Prop :=
  ∀ R : Fin n → Fin n → Prop, (∀ i, R i i) →
    (∀ i j l, R i j → R j l → R i l) → Stable d R → ∃ a : Fin k,
      Vierer.ForkFree R (OnImage d a) ∨ ∃ x z, Flat d a R x z

lemma Flat.shape (s : Flat d a R x z) (o : Inside d π R) : Shape d a R x z := by
  refine ⟨s.xz,s.zx,s.shared,s.cover,?_⟩
  intro i hi h j hj ij
  apply o.anti _ _ _ ij
  apply s.maximal _ hi _ _ hj ij
  rcases h with ⟨xi,ne⟩ | ⟨zi,ne⟩
  · exact .inl ⟨xi,fun ix => ne (o.anti _ _ xi ix)⟩
  · exact .inr ⟨zi,fun iz => ne (o.anti _ _ zi iz)⟩

lemma quotient (good : Criterion d) (π : Fin n → Fin c)
    (onto : Function.Surjective π) (e : Aut c k)
    (run : ∀ w i, π (act d w i) = act e w (π i)) : Criterion e := by
  intro T rr tr st
  have step (b i) : π (d i b) = e (π i) b := run [b] i
  let R (i j) := T (π i) (π j)
  have sr : Stable d R := by
    intro b i j h
    change T (π (d i b)) (π (d j b))
    rw [step,step]
    exact st _ _ _ h
  obtain ⟨a,h⟩ := good R (fun i => rr _) (fun _ _ _ => tr _ _ _) sr
  have lift (i) (hi : OnImage e a i) : ∃ x, OnImage d a x ∧ π x = i := by
    obtain ⟨j,rfl⟩ := hi
    obtain ⟨x,rfl⟩ := onto j
    exact ⟨d x a,⟨x,rfl⟩,step _ _⟩
  refine ⟨a,?_⟩
  rcases h with ff | ⟨x,z,s⟩
  · left
    intro i j l m hi hj hl hm
    obtain ⟨x,hx,rfl⟩ := lift i hi
    obtain ⟨z,hz,rfl⟩ := lift j hj
    obtain ⟨y,hy,rfl⟩ := lift l hl
    obtain ⟨w,hw,rfl⟩ := lift m hm
    exact ff _ _ _ _ hx hz hy hw
  · obtain ⟨y,xy,zy⟩ := s.shared
    refine .inr ⟨π x,π z,s.xz,s.zx,⟨π y,xy,zy⟩,?_,?_⟩
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := lift i hi
      exact s.cover j hj
    · intro i hi strict j hj ij
      obtain ⟨l,hl,rfl⟩ := lift i hi
      obtain ⟨r,hr,rfl⟩ := lift j hj
      exact s.maximal l hl strict r hr ij

lemma criterion_of_four (a : Fin k) (small : (univ.image (fun i => d i a)).card ≤ 4) :
    Criterion d := by
  intro T rr tr _
  refine ⟨a,?_⟩
  by_cases ff : Vierer.ForkFree T (OnImage d a)
  · exact .inl ff
  unfold Vierer.ForkFree at ff
  push Not at ff
  obtain ⟨x,z,y,w,hx,hz,hy,hw,xy,zy,zw,nxz,nzx,nyw,nwy⟩ := ff
  have nyx : ¬ T y x := fun h => nzx (tr _ _ _ zy h)
  have nyz : ¬ T y z := fun h => nxz (tr _ _ _ xy h)
  have nwx : ¬ T w x := fun h => nzx (tr _ _ _ zw h)
  have nwz : ¬ T w z := fun h => nwy (tr _ _ _ h zy)
  have xz : x ≠ z := fun e => nxz (e ▸ rr _)
  have xny : x ≠ y := fun e => nyx (e.symm ▸ rr _)
  have xw : x ≠ w := fun e => nwx (e.symm ▸ rr _)
  have zny : z ≠ y := fun e => nyz (e.symm ▸ rr _)
  have znw : z ≠ w := fun e => nwz (e.symm ▸ rr _)
  have yw : y ≠ w := fun e => nyw (e ▸ rr _)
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
  have four : ({x,z,y,w} : Finset (Fin n)).card = 4 := by
    simp [xz,xny,xw,zny,znw,yw]
  have eq := eq_of_subset_of_card_le sub (show S.card ≤ ({x,z,y,w} : Finset (Fin n)).card by
    rw [four]
    exact small)
  have casesS (i) (hi : OnImage d a i) : i = x ∨ i = z ∨ i = y ∨ i = w := by
    have := mem _ hi
    rwa [← eq,mem_insert,mem_insert,mem_insert,mem_singleton] at this
  refine .inr ⟨x,z,nxz,nzx,⟨y,xy,zy⟩,?_,?_⟩
  · intro i hi
    rcases casesS i hi with rfl | rfl | rfl | rfl
    · exact .inl (rr _)
    · exact .inr (rr _)
    · exact .inl xy
    · exact .inr zw
  · intro i hi strict j hj ij
    have big : i = y ∨ i = w := by
      rcases casesS i hi with rfl | rfl | h
      · rcases strict with g | g
        · exact (g.2 (rr _)).elim
        · exact (nzx g.1).elim
      · rcases strict with g | g
        · exact (nxz g.1).elim
        · exact (g.2 (rr _)).elim
      · exact h
    rcases big with rfl | rfl <;> rcases casesS j hj with rfl | rfl | rfl | rfl
    · exact (nyx ij).elim
    · exact (nyz ij).elim
    · exact rr _
    · exact (nyw ij).elim
    · exact (nwx ij).elim
    · exact (nwz ij).elim
    · exact (nwy ij).elim
    · exact rr _

/-- Ein zugleich minimales und maximales Element wäre in seinem
Vergleichsblock isoliert. -/
theorem room (f : Failure d) (atom : Atom d E) (p : Blocks d E π)
    (o : Ordered d E R) : (high (rev R)).card + (high R).card ≤ n := by
  have dis : Disjoint (high (rev R)) (high R) := by
    apply disjoint_left.mpr
    intro x h g
    obtain ⟨y,ey,ne⟩ := p.no_singleton f x
    have pass (i j) (_ : E x i) (_ : E x j) (ij : R i j) : x = i ↔ x = j := by
      constructor
      · intro e
        subst i
        exact ((high_iff R _).mp g _ ij).symm
      · intro e
        subst j
        exact ((high_iff (rev R) _).mp h _ ij).symm
    exact ne ((block_joined atom o x (fun i => x = i) pass x y (p.eqv.refl _) ey).mp rfl)
  rw [← card_union_of_disjoint dis]
  simpa only [Fintype.card_fin] using card_le_univ (high (rev R) ∪ high R)

/-- Anbindung des veröffentlichten Dreiminima-Satzes von Qwert-ly.
Der Zusammenhang folgt hier daraus, dass 2c ≤ m ≤ 3 nur einen Block zulässt. -/
theorem four_minima (f : Failure d) (atom : Atom d E) (p : Blocks d E π)
    (o : Ordered d E R) (orient : (high (rev R)).card ≤ (high R).card) :
    4 ≤ (high (rev R)).card := by
  by_contra small
  have bound := twice p (p.inside o).dual f
  have c1 : c ≤ 1 := by omega
  have conn (x y) : Relation.ReflTransGen (fun i j => R i j ∨ R j i) x y := by
    let C (z) := Relation.ReflTransGen (fun i j => R i j ∨ R j i) x z
    have pass (i j) (_ : E x i) (_ : E x j) (ij : R i j) : C i ↔ C j :=
      ⟨fun h => Relation.ReflTransGen.tail h (.inl ij),
        fun h => Relation.ReflTransGen.tail h (.inr ij)⟩
    have xy : E x y := (p.cls _ _).mp (Fin.ext (by omega))
    exact (block_joined atom o x C pass _ _ (p.eqv.refl _) xy).mp Relation.ReflTransGen.refl
  apply f.bad
  exact OMA.R_sync_aperiodic_strong_n_1_R1.connected_min_le_three (δ := d) (r := R)
    f.pos f.strong f.ap o.refl o.anti o.trans (fun x y b => o.stable b x y)
    conn (high (rev R)) (high R) (high_iff (rev R)) (high_iff R) (by omega) orient

theorem excluded (f : Failure d) (atom : Atom d E) (p : Blocks d E π)
    (o : Ordered d E R) (orient : (high (rev R)).card ≤ (high R).card)
    (good : Criterion d) : False := by
  obtain ⟨a,ff | ⟨x,z,s⟩⟩ := good R o.refl o.trans o.stable
  · apply forced_four f atom p o ⟨0,f.pos⟩ a
    have image (i) (hi : ∃ x, E ⟨0,f.pos⟩ x ∧ act d [a] x = i) : OnImage d a i := by
      obtain ⟨x,_,e⟩ := hi
      exact ⟨x,e⟩
    exact fun _ _ _ _ hx hz hy hw => ff _ _ _ _ (image _ hx) (image _ hz)
      (image _ hy) (image _ hw)
  · exact f.bad (ZweiUnten.short_reset (s.shape (p.inside o)) (p.inside o) f.strong f.ap
      (four_minima f atom p o orient) orient (room f atom p o))

theorem short_reset (d : Aut n k) (hn : 1 ≤ n) (hs : Strong d) (ha : Aperiodic d)
    (good : Criterion d) : Short d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_contra bad
    have f : Failure d := ⟨hn,hs,ha,bad⟩
    obtain ⟨E,atom⟩ := atom_exists d f.size
    obtain ⟨c,π,less,onto,cls⟩ := number_blocks atom.1 atom.2.2.1
    have hom (a x y) (h : π x = π y) : π (d x a) = π (d y a) :=
      (cls _ _).mpr (atom.2.1 a _ _ ((cls _ _).mp h))
    obtain ⟨e,es,ea,run⟩ := Vierer.quotient_action hs ha π onto hom
    have pos : 1 ≤ c := Fin.pos (π ⟨0,hn⟩)
    obtain ⟨u,cost,i,one⟩ := ih c less e pos es ea (quotient good π onto e run)
    have p : Blocks d E π := by
      refine ⟨atom.1,atom.2.1,onto,cls,⟨u,cost,i,fun x => (run u x).trans (one (π x))⟩,?_⟩
      intro j G hG
      obtain ⟨v,len,hit⟩ := route es j G hG
      exact ⟨v,len,_,hit,fun x hx => by rw [run,hx]⟩
    obtain ⟨R,o⟩ := order_exists ha atom
    rcases le_total (high (rev R)).card (high R).card with h | h
    · exact excluded f atom p o h good
    · exact excluded f atom p (o.dual atom.1) h good

/-- Ein beliebiger Buchstabe von Rang höchstens vier genügt. -/
theorem rank_four (d : Aut n k) (hn : 1 ≤ n) (hs : Strong d) (ha : Aperiodic d)
    (a : Fin k) (small : (univ.image (fun i => d i a)).card ≤ 4) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset d w :=
  short_reset d hn hs ha (criterion_of_four a small)

end VierRang

