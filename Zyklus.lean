import Schranken

/-!
Schranken.md. Das Gleichheitsargument benutzt nur die Mengen H.
Das Orbitargument baut auf Qwert-lys Reduktion R1 auf, insbesondere
orbit_hit_in_subset, iterate_mono und act_replicate. Der Gleichheitsfall
geht auf die Vierminimaarbeit von vavo zurück.
-/

namespace Schranken
open Bildpaar Atomordnung Hindernis ZweiUnten Fuenf Finset
variable {n k c : ℕ} {d : Aut n k} {π : Fin n → Fin c}
  {R : Fin n → Fin n → Prop} {a : Fin k} {x y z : Fin n}
open OMA.R_sync_aperiodic_strong_n_1_R1
variable {C D : Finset (Fin n)} {g : Fin n → Fin n}

structure Orbit (d : Aut n k) (R : Fin n → Fin n → Prop)
    (a : Fin k) (C : Finset (Fin n)) (g : Fin n → Fin n) : Prop where
  low : C ⊆ L R
  step : ∀ i ∈ C, g i ∈ C
  below : ∀ i ∈ C, R (g i) (d i a)
  cycle : ∀ i ∈ C, ∀ j ∈ C, ∃ l : ℕ, 1 ≤ l ∧ g^[l] i = j

def Meets (d : Aut n k) (R : Fin n → Fin n → Prop) (C : Finset (Fin n))
    (w : List (Fin k)) := ∀ i, ∃ x ∈ C, R x (act d w i)

/-- Eine aperiodische Wirkung führt die Punkte eines projizierten
Zyklus zu demselben oberen Fixpunkt. -/
lemma Orbit.limit (s : Orbit d R a C g) (p : Flow d π R) (ne : C.Nonempty) :
    ∃ r : Fin n, ∃ l : ℕ, (fun i => d i a)^[l] = (fun i => d i a)^[l+1] ∧
      d r a = r ∧ ∀ x ∈ C, R x r ∧ (fun i => d i a)^[l] x = r := by
  let f (i) := d i a
  obtain ⟨l,hl⟩ := p.f.ap [a]
  change f^[l] = f^[l+1] at hl
  have mono : ∀ i j, R i j → R (f i) (f j) := p.o.stable a
  have track (t : ℕ) (i) (hi : i ∈ C) :
      g^[t] i ∈ C ∧ R (g^[t] i) (f^[t] i) ∧ R (f^[l] (g^[t] i)) (f^[l] i) := by
    induction t with
    | zero => exact ⟨hi,p.o.refl i,p.o.refl _⟩
    | succ t ih =>
      obtain ⟨mem,real,lim⟩ := ih
      have one := s.below _ mem
      have cmp := iterate_mono mono l one
      rw [iterate_absorb hl _] at cmp
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact ⟨s.step _ mem,p.o.trans _ _ _ one (mono _ _ real),p.o.trans _ _ _ cmp lim⟩
  have ordered (i j) (hi : i ∈ C) (hj : j ∈ C) : R (f^[l] i) (f^[l] j) := by
    obtain ⟨t,_,e⟩ := s.cycle j hj i hi
    have le := (track t j hj).2.2
    rwa [e] at le
  obtain ⟨u,hu⟩ := ne
  refine ⟨f^[l] u,l,hl,iterate_fixed hl u,?_⟩
  intro i hi
  have eq := p.o.anti _ _ (ordered i u hi hu) (ordered u i hu hi)
  refine ⟨?_,eq⟩
  obtain ⟨r,hr,loop⟩ := s.cycle i hi i hi
  have stable (m : ℕ) : g^[m*r] i = i := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul,Function.iterate_add_apply,loop,ih]
  have ge : l ≤ l*r := Nat.le_mul_of_pos_right _ hr
  have up := (track (l*r) i hi).2.1
  rwa [stable l,iterate_stable_ge hl ge,eq] at up

/-- Der Bereich zwischen dem Zyklus und seinem oberen Fixpunkt. -/
structure Chamber (d : Aut n k) (R : Fin n → Fin n → Prop) (a : Fin k)
    (C D : Finset (Fin n)) (r : Fin n) : Prop where
  base : C ⊆ L R
  top : r ∈ D
  sub : C ⊆ D
  up : ∀ i ∈ D, R i r
  down : ∀ i ∈ D, ∃ j ∈ C, R j i
  hit : ∀ i ∈ C, (fun x => d x a)^[D.card-1] i = r

lemma Orbit.chamber (s : Orbit d R a C g) (p : Flow d π R) (ne : C.Nonempty) :
    ∃ D r, Chamber d R a C D r := by
  classical
  obtain ⟨r,l,hl,fix,all⟩ := s.limit p ne
  let D := univ.filter (fun i => R i r ∧ ∃ j ∈ C, R j i)
  have iff (i) : i ∈ D ↔ R i r ∧ ∃ j ∈ C, R j i := by simp [D]
  have sub : C ⊆ D := fun i hi => (iff _).mpr ⟨(all _ hi).1,i,hi,p.o.refl _⟩
  obtain ⟨j,hj⟩ := ne
  have top : r ∈ D := (iff _).mpr ⟨p.o.refl _,j,hj,(all _ hj).1⟩
  have closed (i) (hi : i ∈ D) : d i a ∈ D := by
    obtain ⟨ir,t,ht,ti⟩ := (iff _).mp hi
    have up := p.o.stable a _ _ ir
    rw [fix] at up
    exact (iff _).mpr ⟨up,g t,s.step _ ht,
      p.o.trans _ _ _ (s.below _ ht) (p.o.stable a _ _ ti)⟩
  exact ⟨D,r,s.low,top,sub,fun i h => ((iff _).mp h).1,fun i h => ((iff _).mp h).2,
    fun i hi => orbit_hit_in_subset hl top closed (sub hi) (all _ hi).2⟩

variable {r : Fin n} {w : List (Fin k)}

lemma Chamber.reach (s : Chamber d R a C D r) (p : Flow d π R)
    (h : Meets d R C w) : r ∈ H d R (w.length + (D.card-1)) := by
  refine (in_H _ _ _ _).mpr ⟨w ++ List.replicate (D.card-1) a,by simp,?_⟩
  intro i
  obtain ⟨x,hx,le⟩ := h i
  rw [append_act]
  have up := stable_act p.o.stable (List.replicate (D.card-1) a) le
  have eq : act d (List.replicate (D.card-1) a) x = r :=
    (act_replicate d _ _ _).trans (s.hit _ hx)
  rwa [eq] at up

lemma Chamber.outside (s : Chamber d R a C D r) (hx : x ∈ L R)
    (out : x ∉ C) : x ∉ D := by
  intro mem
  obtain ⟨j,hj,le⟩ := s.down _ mem
  have eq := (high_iff (rev R) _).mp hx _ le
  exact out (eq ▸ hj)

lemma Chamber.length (s : Chamber d R a C D r) (p : Flow d π R) (hx : x ∈ L R)
    (out : x ∉ C) : D.card + (high R).card ≤ n := by
  have except : Disjoint (insert x (D.erase r)) (high R) := by
    apply disjoint_left.mpr
    intro i hi hg
    rcases mem_insert.mp hi with rfl | m
    · exact disjoint_left.mp p.dis hx hg
    · obtain ⟨ne,mem⟩ := mem_erase.mp m
      exact ne (((high_iff R i).mp hg _ (s.up _ mem)).symm)
  have le := card_le_univ (insert x (D.erase r) ∪ high R)
  have miss : x ∉ D.erase r := fun e => s.outside hx out (mem_erase.mp e).2
  rw [card_union_of_disjoint except,card_insert_of_notMem miss,card_erase_of_mem s.top,
    Fintype.card_fin] at le
  omega

lemma Chamber.low_count (s : Chamber d R a C D r) (p : Flow d π R) (h : Meets d R C w)
    (lt : w.length + (D.card-1) < n) :
    (high R).card ≤ w.length := by
  have pos := card_pos.mpr (show D.Nonempty from ⟨r,s.top⟩)
  have mem := s.reach p h
  have inc : D ⊆ H d R (w.length + (D.card-1)) := fun i hi => p.down mem (s.up _ hi)
  have le := card_le_card inc
  have := p.cap lt ⟨_,mem⟩
  omega

/-- Scharfer Gleichheitsfall bei beliebig vielen globalen Minimalpunkten.
Schon die Länge M reicht im hypothetischen Gegenbeispiel nicht aus, um
den gesamten Automaten über einen nichttrivialen Zyklus zu bringen. -/
theorem Chamber.barrier (s : Chamber d R a C D r) (p : Flow d π R)
    (big : 2 ≤ C.card) (h : Meets d R C w) (cost : w.length ≤ (high R).card) : False := by
  have pos := le_trans big (card_le_card s.sub)
  have some := card_pos.mpr (show (high R).Nonempty from by
    obtain ⟨i,hi,_⟩ := p.o.above r
    exact ⟨i,hi⟩)
  by_cases eq : C = L R
  · have all : Meets d R C [] := by
      intro i
      obtain ⟨j,hj,le⟩ := p.o.dual.above i
      exact ⟨j,eq.symm ▸ hj,le⟩
    have size := card_le_univ D
    rw [Fintype.card_fin] at size
    have z := s.low_count p all (by simp only [List.length_nil]; omega)
    simp only [List.length_nil] at z
    omega
  have lt : C.card < (L R).card := lt_of_not_ge (fun ge => eq (eq_of_subset_of_card_le s.base ge))
  obtain ⟨i,hi,e,j,hj,out,le⟩ := p.exit C (card_pos.mp (by omega)) s.base lt
  have room := s.length p hj out
  let t := (high R).card + (D.card-1)
  have tn : t < n := by unfold t; omega
  have mem : r ∈ H d R t := grow (by unfold t; omega) (s.reach p h)
  have inc : D ⊆ H d R t := fun i hi => p.down mem (s.up _ hi)
  have full : D = H d R t := by
    apply eq_of_subset_of_card_le inc
    have := p.cap tn ⟨_,mem⟩
    unfold t at *
    omega
  have jmiss : j ∉ H d R t := fun m => s.outside hj out (full.symm ▸ m)
  have jr := p.o.trans _ _ _ le (p.o.stable e _ _ (s.up _ (s.sub hi)))
  have remiss : d r e ∉ H d R t := fun m => jmiss (p.down m jr)
  have re := p.next mem e
  have jmem := p.down re jr
  have equal : d r e = j := by
    by_contra diff
    have nxt : insert (d r e) (insert j D) ⊆ H d R (t+1) :=
      insert_subset re (insert_subset jmem (Subset.trans inc (grow (Nat.le_succ t))))
    have absent : d r e ∉ insert j D := fun m =>
      (mem_insert.mp m).elim diff (fun m => remiss (inc m))
    have under : t+1 < n := by
      by_contra bad
      have outmax : r ∉ high R := by
        intro hr
        obtain ⟨u,hu,over⟩ := (in_H _ _ _ _).mp mem
        exact p.f.bad ⟨u,by omega,r,fun x => (high_iff R _).mp hr _ (over x)⟩
      have dis : Disjoint (insert j D) (high R) := by
        apply disjoint_left.mpr
        intro i ix highi
        rcases mem_insert.mp ix with rfl | hx
        · exact disjoint_left.mp p.dis hj highi
        · have e := (high_iff R _).mp highi _ (s.up _ hx)
          exact outmax (e.symm ▸ highi)
      have bound := card_le_univ (insert j D ∪ high R)
      rw [card_union_of_disjoint dis,card_insert_of_notMem (s.outside hj out),
        Fintype.card_fin] at bound
      unfold t at *
      omega
    have bound := card_le_card nxt
    rw [card_insert_of_notMem absent,card_insert_of_notMem (s.outside hj out)] at bound
    have := p.cap under ⟨_,re⟩
    unfold t at *
    omega
  apply jmiss
  refine (in_H _ _ _ _).mpr ⟨w ++ [e],by
    simp only [List.length_append,List.length_singleton]
    unfold t
    omega,?_⟩
  intro x
  obtain ⟨m,hm,mx⟩ := h x
  have low := p.o.stable e _ _ (s.up m (s.sub hm))
  rw [equal] at low
  have actual := (high_iff (rev R) _).mp hj _ low
  rw [append_act]
  have hit := p.o.stable e _ _ mx
  rwa [actual] at hit

theorem Orbit.barrier (s : Orbit d R a C g) (p : Flow d π R)
    (big : 2 ≤ C.card) (h : Meets d R C w) (cost : w.length ≤ (high R).card) : False := by
  obtain ⟨D,r,u⟩ := s.chamber p (card_pos.mp (by omega))
  exact u.barrier p big h cost

end Schranken

