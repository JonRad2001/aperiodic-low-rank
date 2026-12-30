import VierOrbit
import TafelNull
import TafelPaar

/-!
Die Regel für ein einzelnes Paar als Ziel auf vier Minimalpunkten.
Ausgangsaussage und Normalisierung in VierPaar.md.
-/
namespace VierRegeln
open Bildpaar Atomordnung Hindernis ZweiUnten Fuenf Schranken Finset
variable {n k c : ℕ} {d : Aut n k} {π : Fin n → Fin c} {R : Fin n → Fin n → Prop}
  {f : Fin k → Row} {e : I → Fin n}
variable {a : Fin k} {p q r s : Fin n}

lemma pair_rows {A : Row → Prop} (u : Rules A 4) (g : Row) (hg : A g)
    (p : g.p = 0 ∨ g.p = 1) (q : g.q = 0 ∨ g.q = 1)
    (r : g.r = 0) (s : g.s = 0 ∨ g.s = 1) : False := by
  rcases g with ⟨p0,p1,p2,p3⟩
  change p0 = 0 ∨ p0 = 1 at p
  change p1 = 0 ∨ p1 = 1 at q
  change p2 = 0 at r
  change p3 = 0 ∨ p3 = 1 at s
  subst p2
  rcases p with rfl | rfl <;> rcases q with rfl | rfl <;> rcases s with rfl | rfl
  · exact u.one (.step .start hg) 0 rfl (by decide)
  · exact u.one (.step (.step .start hg) hg) 0 rfl (by decide)
  · exact TafelNull.impossible u hg
  · exact TafelPaar.impossible u hg
  · exact u.cyc (.step .start hg) hg 0 (by decide) (by decide)
  · exact u.cyc (.step .start hg) hg 0 (by decide) (by decide)
  · exact u.one (.step (.step .start hg) hg) 1 rfl (by decide)
  · exact u.one (.step (.step .start hg) hg) 1 rfl (by decide)

lemma four_labels (b : Four d π R) (hp : p ∈ L R) (hq : q ∈ L R)
    (hr : r ∈ L R) (hs : s ∈ L R) (pq : p ≠ q) (pr : p ≠ r) (ps : p ≠ s)
    (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s) :
    ∃ e, Labels R e ∧ e 0 = p ∧ e 1 = q ∧ e 2 = r ∧ e 3 = s := by
  let e (i : I) := match i.val with
    | 0 => p
    | 1 => q
    | 2 => r
    | _ => s
  have inj : Function.Injective e := by
    intro i j eq
    rcases digits i with rfl | rfl | rfl | rfl <;>
      rcases digits j with rfl | rfl | rfl | rfl
    · rfl
    · exact (pq eq).elim
    · exact (pr eq).elim
    · exact (ps eq).elim
    · exact (pq eq.symm).elim
    · rfl
    · exact (qr eq).elim
    · exact (qs eq).elim
    · exact (pr eq.symm).elim
    · exact (qr eq.symm).elim
    · rfl
    · exact (rs eq).elim
    · exact (ps eq.symm).elim
    · exact (qs eq.symm).elim
    · exact (rs eq.symm).elim
    · rfl
  exact ⟨e,Labels.make b.four inj (all4 hp hq hr hs),rfl,rfl,rfl,rfl⟩

lemma target_oriented (b : Four d π R) (hp : p ∈ L R) (hq : q ∈ L R)
    (hr : r ∈ L R) (hs : s ∈ L R) (pq : p ≠ q) (pr : p ≠ r) (ps : p ≠ s)
    (qr : q ≠ r) (qs : q ≠ s) (rs : r ≠ s)
    (cover : ∀ x, R p (d x a) ∨ R q (d x a)) (rp : R p (d r a)) : False := by
  classical
  obtain ⟨e,l,rfl,rfl,rfl,rfl⟩ := four_labels b hp hq hr hs pq pr ps qr qs rs
  choose v hv using l.selector b.toFlow
  let t (i : I) : I := if R (e 0) (d (e i) a) then 0 else 1
  have good (i : I) : R (e (t i)) (d (e i) a) := by
    unfold t
    split
    · assumption
    · exact (cover _).resolve_left (by assumption)
  let f (z : Fin k) : Row := if z = a then ⟨t 0,t 1,t 2,t 3⟩ else
    ⟨v z 0,v z 1,v z 2,v z 3⟩
  have proj (z) : ∀ i, R (e (read (f z) i)) (d (e i) z) := by
    by_cases h : z = a
    · subst z
      simp only [f,if_pos rfl]
      exact all4 (good 0) (good 1) (good 2) (good 3)
    · simp only [f,if_neg h]
      exact all4 (hv z 0) (hv z 1) (hv z 2) (hv z 3)
  have m : Model d π R e f := ⟨b,l,proj⟩
  have either (i : I) : t i = 0 ∨ t i = 1 := by
    unfold t
    split <;> simp
  have r0 : t 2 = 0 := if_pos rp
  exact pair_rows (m.rules 4 b.many) ⟨t 0,t 1,t 2,t 3⟩ ⟨a,if_pos rfl⟩
    (either 0) (either 1) r0 (either 3)

theorem no_target (b : Four d π R) (hp : p ∈ L R) (hq : q ∈ L R)
    (cover : ∀ x, R p (d x a) ∨ R q (d x a)) : False := by
  by_cases same : p = q
  · subst q
    have mem : p ∈ H d R 1 := (in_H _ _ _ _).mpr ⟨[a],by simp,fun x => (cover x).elim id id⟩
    have := b.many
    have := b.early mem
    omega
  have sub : ({p,q} : Finset (Fin n)) ⊆ L R :=
    insert_subset hp (singleton_subset_iff.mpr hq)
  have two : (L R \ {p,q}).card = 2 := by rw [card_sdiff_of_subset sub,b.four,card_pair same]
  obtain ⟨r,s,rs,eq⟩ := card_eq_two.mp two
  have rest (i) (hi : i ∈ ({r,s} : Finset (Fin n))) : i ∈ L R ∧ p ≠ i ∧ q ≠ i := by
    rw [← eq,mem_sdiff,mem_insert,mem_singleton] at hi
    exact ⟨hi.1,fun e => hi.2 (.inl e.symm),fun e => hi.2 (.inr e.symm)⟩
  obtain ⟨hr,pr,qr⟩ := rest r (by simp)
  obtain ⟨hs,ps,qs⟩ := rest s (by simp)
  rcases cover r with rp | rq
  · exact target_oriented b hp hq hr hs same pr ps qr qs rs cover rp
  · exact target_oriented b hq hp hr hs (Ne.symm same) qr qs pr ps rs (fun x => (cover x).symm) rq

end VierRegeln

