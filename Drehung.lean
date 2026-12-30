import Hindernis

/-!
Lokales Dreipunktlemma für die Nachbarschaft in FuenfRang.md.
Die Idee, mit dem kürzeren Wort zu beginnen, stammt aus
winsid96, R2.H1.R1, shorter_first. Hier wird nur die Wirkung auf
einer dreielementigen invarianten Menge vorausgesetzt.
-/
namespace Drehung
open Bildpaar Atomordnung Hindernis Finset
variable {n k : ℕ} {d : Aut n k} {p q r : Fin n} {f g : List (Fin k)}
  {C : Finset (Fin n)}

def Keeps (d : Aut n k) (f : List (Fin k)) (C : Finset (Fin n)) :=
  ∀ x ∈ C, act d f x ∈ C

def Same (d : Aut n k) (f : List (Fin k)) (C : Finset (Fin n)) :=
  ∃ t, ∀ x ∈ C, act d f x = t

structure Triple (C : Finset (Fin n)) (p q r : Fin n) : Prop where
  pq : p ≠ q
  pr : p ≠ r
  qr : q ≠ r
  items : ∀ i, i ∈ C ↔ i = p ∨ i = q ∨ i = r

lemma Triple.flip (t : Triple C p q r) : Triple C q p r := by
  refine ⟨t.pq.symm,t.qr,t.pr,?_⟩
  intro i
  rw [t.items]
  exact or_left_comm

lemma Triple.swap (t : Triple C p q r) : Triple C p r q := by
  refine ⟨t.pr,t.pq,t.qr.symm,?_⟩
  intro i
  rw [t.items]
  exact or_congr Iff.rfl or_comm

lemma Triple.left (t : Triple C p q r) : p ∈ C := (t.items _).mpr (.inl rfl)
lemma Triple.mid (t : Triple C p q r) : q ∈ C := (t.items _).mpr (.inr (.inl rfl))
lemma Triple.right (t : Triple C p q r) : r ∈ C := (t.items _).mpr (.inr (.inr rfl))

lemma Triple.same (t : Triple C p q r) (z : Fin n)
    (u : act d f p = z) (v : act d f q = z) (w : act d f r = z) : Same d f C := by
  refine ⟨z,?_⟩
  intro x hx
  rcases (t.items _).mp hx with rfl | rfl | rfl
  · exact u
  · exact v
  · exact w

lemma no_rotate (ha : Aperiodic d) (ne : p ≠ q) (e : act d f p = q)
    (u : act d f q = r) (v : act d f r = p) : False := by
  have separate (j : ℕ) (x y z : Fin n) (xy : act d f x = y) (yz : act d f y = z)
      (zx : act d f z = x) (eq : (act d f)^[j] x = (act d f)^[j] y) : x = y := by
    induction j generalizing x y z with
    | zero => exact eq
    | succ j ih =>
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,xy,yz] at eq
      have same := ih y z x yz zx xy eq
      have eq' : act d f z = act d f y := congrArg _ same.symm
      rw [zx,yz] at eq'
      exact eq'.trans same.symm
  obtain ⟨j,s⟩ := ha f
  have eq := congrFun s p
  rw [Function.iterate_succ_apply,e] at eq
  exact ne (separate j p q r e u v eq)

lemma Triple.tail (t : Triple C p q r) (ha : Aperiodic d) (kf : Keeps d f C)
    (e : act d f p = q) (u : act d f q = r) : act d f r = r := by
  rcases (t.items _).mp (kf _ t.right) with a | a | a
  · exact (no_rotate ha t.pq e u a).elim
  · exact (no_exchange ha q r t.qr f u a).elim
  · exact a

lemma Triple.fix_if (t : Triple C p q r) (ha : Aperiodic d) (kf : Keeps d f C)
    (e : act d f p = q) (ns : ¬ Same d (f ++ f) C) :
    act d f q = q ∧ act d f r = r := by
  rcases (t.items _).mp (kf _ t.mid) with a | a | a
  · exact (no_exchange ha p q t.pq f e a).elim
  · refine ⟨a,?_⟩
    rcases (t.items _).mp (kf _ t.right) with h | h | h
    · exact (ns (t.same q (by rw [append_act,e,a]) (by rw [append_act,a,a])
        (by rw [append_act,h,e]))).elim
    · exact (ns (t.same q (by rw [append_act,e,a]) (by rw [append_act,a,a])
        (by rw [append_act,h,a]))).elim
    · exact h
  · have h := t.tail ha kf e a
    exact (ns (t.same r (by rw [append_act,e,a]) (by rw [append_act,a,h])
      (by rw [append_act,h,h]))).elim

lemma Triple.first (t : Triple C p q r) (ha : Aperiodic d)
    (kf : Keeps d f C) (kg : Keeps d g C)
    (pf : act d f p ≠ p) (qg : act d g q ≠ q)
    (hit : act d f p = r ∨ act d g q = r) :
    Same d (f ++ f) C ∨ Same d (f ++ g) C ∨ Same d (g ++ f) C := by
  by_cases same : Same d (f ++ f) C
  · exact .inl same
  right
  rcases ((t.items _).mp (kf _ t.left)).resolve_left pf with e | e
  · obtain ⟨fq,fr⟩ := t.fix_if ha kf e same
    have gq := hit.resolve_left (fun h => t.qr (e.symm.trans h))
    have uq : act d (g ++ f) q = r := by rw [append_act,gq,fr]
    have gr : act d g r = r := by
      rcases (t.items _).mp (kg _ t.right) with gr | gr | gr
      · exact (no_exchange ha q r t.qr (g ++ f) uq (by rw [append_act,gr,e])).elim
      · exact (no_exchange ha q r t.qr (g ++ f) uq (by rw [append_act,gr,fq])).elim
      · exact gr
    exact .inl (t.same r (by rw [append_act,e,gq]) (by rw [append_act,fq,gq])
      (by rw [append_act,fr,gr]))
  · obtain ⟨fr,fq⟩ := t.swap.fix_if ha kf e same
    have merge (z) (hz : z ∈ C) (ne : act d g z ≠ q) : act d (g ++ f) z = r := by
      rw [append_act]
      rcases (t.items _).mp (kg _ hz) with h | h | h
      · rwa [h]
      · exact (ne h).elim
      · rwa [h]
    have uq := merge q t.mid qg
    have nr : act d g r ≠ q := fun gr =>
      no_exchange ha q r t.qr (g ++ f) uq (by rw [append_act,gr,fq])
    by_cases gp : act d g p = q
    · have gq : act d g q = r := by
        rcases (t.items _).mp (kg _ t.mid) with h | h | h
        · exact (no_exchange ha p q t.pq g gp h).elim
        · exact (qg h).elim
        · exact h
      have gr := t.tail ha kg gp gq
      exact .inl (t.same r (by rw [append_act,e,gr]) (by rw [append_act,fq,gq])
        (by rw [append_act,fr,gr]))
    · exact .inr (t.same r (merge p t.left gp) uq (merge r t.right nr))

theorem combine (t : Triple C p q r) (ha : Aperiodic d)
    (kf : Keeps d f C) (kg : Keeps d g C)
    (pf : act d f p ≠ p) (qg : act d g q ≠ q)
    (hit : act d f p = r ∨ act d g q = r) :
    ∃ h : List (Fin k), h.length ≤ f.length + g.length ∧ Same d h C := by
  rcases le_total f.length g.length with le | le
  · rcases t.first ha kf kg pf qg hit with s | s | s
    · exact ⟨_,by rw [List.length_append]; omega,s⟩
    · exact ⟨_,by rw [List.length_append],s⟩
    · exact ⟨_,by rw [List.length_append]; omega,s⟩
  · rcases t.flip.first ha kg kf qg pf hit.symm with s | s | s
    · exact ⟨_,by rw [List.length_append]; omega,s⟩
    · exact ⟨_,by rw [List.length_append]; omega,s⟩
    · exact ⟨_,by rw [List.length_append],s⟩

end Drehung

