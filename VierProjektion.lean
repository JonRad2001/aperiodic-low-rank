import VierRegeln

/-!
Von der realen Wirkung über den Minimalpunkten zu den abstrakten
Ausschlussregeln. Quellen und Herleitung in VierPaar.md und Schranken.md.
-/
namespace VierRegeln
open Bildpaar Atomordnung Hindernis ZweiUnten Fuenf Schranken Finset
variable {n k c : ℕ} {d : Aut n k} {π : Fin n → Fin c} {R : Fin n → Fin n → Prop}
  {f : Fin k → Row} {e : I → Fin n}

/-- Ein kleinstes Gesamtbild wird von jedem Rückkehrwort punktweise
festgehalten. Durch starken Zusammenhang ist es einelementig. -/
theorem merge_exists (p : Flow d π R) : ∃ w, Reset d w := by
  classical
  let size (l : ℕ) := ∃ w : List (Fin k), (univ.image (act d w)).card = l
  have some : ∃ l, size l := ⟨_,[],rfl⟩
  obtain ⟨w,hw⟩ := Nat.find_spec some
  let S := univ.image (act d w)
  have fixed (v : List (Fin k)) (x) (hx : x ∈ S) : x = act d (v ++ w) x := by
    let h := act d (v ++ w)
    have closed (i) (_ : i ∈ S) : h i ∈ S := by
      unfold h
      rw [append_act]
      exact mem_image_of_mem _ (mem_univ _)
    have eq : S.image h = univ.image (act d (w ++ (v ++ w))) := by
      rw [show S = univ.image (act d w) from rfl,image_image]
      have fn : (h ∘ act d w) = act d (w ++ (v ++ w)) :=
        funext fun i => (append_act d w (v ++ w) i).symm
      rw [fn]
    have lower : S.card ≤ (S.image h).card := by
      rw [eq]
      change (univ.image (act d w)).card ≤ _
      rw [hw]
      exact Nat.find_min' some ⟨_,rfl⟩
    exact fixed_on p.f.ap _ S closed (card_image_iff.mp (le_antisymm card_image_le lower)) x hx
  let z := act d w ⟨0,p.f.pos⟩
  refine ⟨w,z,?_⟩
  intro i
  obtain ⟨v,hv⟩ := p.f.strong (act d w i) z
  have a := fixed v (act d w i) (mem_image_of_mem _ (mem_univ _))
  rw [append_act,hv] at a
  exact a.trans (fixed [] z (mem_image_of_mem _ (mem_univ _))).symm

def Occ (f : Fin k → Row) (u : Row) : Prop := ∃ a : Fin k, f a = u

def small (f : Fin k → Row) : Aut 4 k := fun i a => read (f a) i

structure Labels (R : Fin n → Fin n → Prop) (e : I → Fin n) : Prop where
  inj : Function.Injective e
  mem : ∀ i, e i ∈ L R
  all : ∀ x ∈ L R, ∃ i, e i = x

structure Model (d : Aut n k) (π : Fin n → Fin c) (R : Fin n → Fin n → Prop)
    (e : I → Fin n) (maps : Fin k → Row) : Prop extends Four d π R, Labels R e where
  proj : ∀ a i, R (e (read (maps a) i)) (d (e i) a)

lemma Model.lower (b : Model d π R e f) (w : List (Fin k)) (i : I)
    (x : Fin n) (le : R (e i) x) :
    R (e (act (small f) w i)) (act d w x) := by
  induction w generalizing i x with
  | nil => exact le
  | cons a w ih =>
    exact ih (read (f a) i) (d x a)
      (b.o.trans _ _ _ (b.proj _ _) (b.o.stable _ _ _ le))

lemma Model.hit (b : Model d π R e f) (i j : I) (w : List (Fin k))
    (h : act d w (e i) = e j) : act (small f) w i = j := by
  have r := b.lower w i _ (b.o.refl _)
  rw [h] at r
  exact b.inj ((high_iff (rev R) _).mp (b.mem j) _ r)

lemma Model.strong_proj (b : Model d π R e f) : Strong (small f) := by
  intro i j
  obtain ⟨w,h⟩ := b.f.strong (e i) (e j)
  exact ⟨w,b.hit i j w h⟩

lemma Model.sync_proj (b : Model d π R e f) : ∃ w, Reset (small f) w := by
  obtain ⟨u,t,ht⟩ := merge_exists b.toFlow
  obtain ⟨v,hv⟩ := b.f.strong t (e 0)
  exact ⟨u ++ v,0,fun i => b.hit i 0 _ (by rw [append_act,ht,hv])⟩

lemma cut_data (c : Cut) :
    (∃ i j, color c i = true ∧ color c j = false) ∨
      ((∃ i j, pair c i j = true) ∧ ∀ i, pair c i i = false) := by
  cases c <;> decide

lemma Model.leaves_cut (b : Model d π R e f) (u : Cut) :
    ∃ r, Occ f r ∧ leaves u r = true := by
  by_contra! h
  have point (a : Fin k) (i : I) (hi : color u i = true) :
      color u (read (f a) i) = true := by
    by_contra bad
    have ex : leaves u (f a) = true := by
      apply (some4_iff _).mpr
      exact ⟨i,Bool.or_eq_true _ _ |>.mpr (.inl (by simp [hi,bad]))⟩
    have no := h (f a) ⟨a,rfl⟩
    simp [ex] at no
  have two (a : Fin k) (i j : I) (hij : pair u i j = true) :
      pair u (read (f a) i) (read (f a) j) = true := by
    by_contra bad
    have ex : leaves u (f a) = true := by
      apply (some4_iff _).mpr
      refine ⟨i,?_⟩
      rw [Bool.or_eq_true]
      exact .inr ((some4_iff _).mpr ⟨j,by simp [hij,bad]⟩)
    have no := h (f a) ⟨a,rfl⟩
    simp [ex] at no
  rcases cut_data u with ⟨i,j,hi,hj⟩ | ⟨⟨i,j,hij⟩,irr⟩
  · have follow (w : List (Fin k)) (x : I) (hx : color u x = true) :
        color u (act (small f) w x) = true := by
      induction w generalizing x with
      | nil => exact hx
      | cons a w ih => exact ih _ (point a _ hx)
    obtain ⟨v,hv⟩ := b.strong_proj i j
    have eq := follow v i hi
    rw [hv,hj] at eq
    contradiction
  · have follow (w : List (Fin k)) (x y : I) (hx : pair u x y = true) :
        pair u (act (small f) w x) (act (small f) w y) = true := by
      induction w generalizing x y with
      | nil => exact hx
      | cons a w ih => exact ih _ _ (two a _ _ hx)
    obtain ⟨v,t,hv⟩ := b.sync_proj
    have eq := follow v i j hij
    rw [hv,hv,irr] at eq
    contradiction

lemma Seen.actual {l : ℕ} {u : Row} (h : Seen (Occ f) l u) :
    ∃ w : List (Fin k), w.length = l ∧ ∀ i, act (small f) w i = read u i := by
  induction h with
  | start => exact ⟨[],rfl,fun i => (first_read i).symm⟩
  | @step n u v _ hv ih =>
    obtain ⟨w,hw,atw⟩ := ih
    obtain ⟨a,ha⟩ := hv
    refine ⟨w ++ [a],by simp [hw],?_⟩
    intro i
    rw [append_act,atw,join_read]
    change read (f a) (read u i) = _
    rw [ha]

lemma Model.bound {l : ℕ} {u : Row} (b : Model d π R e f)
    (h : Seen (Occ f) l u) (i) (eq : u = same i) : e i ∈ H d R l := by
  obtain ⟨w,hw,atw⟩ := h.actual
  refine (in_H _ _ _ _).mpr ⟨w,hw.le,?_⟩
  intro x
  obtain ⟨j,hj,le⟩ := b.o.dual.above x
  obtain ⟨m,rfl⟩ := b.all _ hj
  have r := b.lower w m _ le
  rwa [atw,eq,same_read] at r

lemma Model.unique {l t : ℕ} {u v : Row} (b : Model d π R e f)
    (hu : Seen (Occ f) l u) (hv : Seen (Occ f) t v) (i j)
    (eu : u = same i) (ev : v = same j) (ne : i ≠ j)
    (cl : l ≤ (high R).card) (ct : t ≤ (high R).card) : False := by
  have size := b.space
  have four := b.four
  have le := b.budget (t := (high R).card) (by omega)
  exact ne (b.inj (card_le_one.mp (show (H d R (high R).card).card ≤ 1 by omega)
    _ (grow cl (b.bound hu i eu)) _ (grow ct (b.bound hv j ev))))

end VierRegeln

