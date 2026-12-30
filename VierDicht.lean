import VierOrbit
import TafelDicht

/-!
Der Fall mit vier Minimalpunkten, mindestens fünf Maximalpunkten und
einer bis Zeit fünf erreichten unteren Schranke. Die Eintrittszeiten
in H bestimmen die Beschriftung der vier Minimalpunkte.
-/
namespace VierRegeln
open Bildpaar Atomordnung Hindernis ZweiUnten Fuenf Schranken Finset
variable {n k c : ℕ} {d : Aut n k} {π : Fin n → Fin c} {R : Fin n → Fin n → Prop}
  {f : Fin k → Row} {e : I → Fin n}

structure Timing (d : Aut n k) (R : Fin n → Fin n → Prop) (e : I → Fin n) :
    Prop extends Labels R e where
  arrive : ∀ i, e i ∈ H d R (5+i.val)
  wait : ∀ i t, e i ∈ H d R t → 5 + i.val ≤ t

lemma make_timing (p : Four d π R) (many : (high R).card = 5)
    (start : (H d R 5).Nonempty) : ∃ e, Timing d R e := by
  have full (i : I) : H d R (5+i.val) ⊆ L R ∧ (H d R (5+i.val)).card = i.val+1 := by
    have le : i.val < (L R).card := by rw [p.four]; exact i.isLt
    simpa only [many] using p.full (many.symm ▸ start) i.val le
  have existsLabel (i : I) : ∃ x ∈ H d R (5+i.val), x ∉ H d R (4+i.val) := by
    have space := p.space
    have four := p.four
    have lt := i.isLt
    have bound := p.budget (t := 4+i.val) (by omega)
    have count := (full i).2
    by_contra! h
    have cmp := card_le_card (show H d R (5+i.val) ⊆ H d R (4+i.val) from h)
    omega
  choose e he outside using existsLabel
  have wait (i : I) (t : ℕ) (h : e i ∈ H d R t) : 5 + i.val ≤ t := by
    by_contra bad
    exact outside i (grow (by omega) h)
  have inj : Function.Injective e := by
    intro i j same
    have a := wait i _ (show e i ∈ H d R (5+j.val) by rw [same]; exact he j)
    have b := wait j _ (show e j ∈ H d R (5+i.val) by rw [← same]; exact he i)
    exact Fin.ext (by omega)
  exact ⟨e,Labels.make p.four inj (fun i => (full i).1 (he i)),he,wait⟩

lemma Timing.legal (t : Timing d R e) (b : Model d π R e f)
    (many : (high R).card = 5) (start : (H d R 5).Nonempty)
    {r : Row} (hr : Occ f r) : Legal r := by
  obtain ⟨a,rfl⟩ := hr
  have bound (i : I) : (read (f a) i).val ≤ i.val + 1 := by
    have h := t.wait _ _ (b.down (b.next (t.arrive i) a) (b.proj a i))
    omega
  have actual (i : I) (hi : i.val < 3) : act d [a] (e i) = e (read (f a) i) := by
    have full := b.full (many.symm ▸ start) (i.val+1) (by rw [b.four]; omega)
    rw [many,← Nat.add_assoc] at full
    have mem := full.1 (b.next (t.arrive i) a)
    exact ((high_iff (rev R) _).mp mem _ (b.proj a i)).symm
  have h0 : act d [a] (e 0) = e (f a).p := actual 0 (by decide)
  have h1 : act d [a] (e 1) = e (f a).q := actual 1 (by decide)
  have h2 : act d [a] (e 2) = e (f a).r := actual 2 (by decide)
  have a01 := b.inj.ne (show (0 : I) ≠ 1 by decide)
  have a12 := b.inj.ne (show (1 : I) ≠ 2 by decide)
  refine ⟨bound 0,bound 1,?_,?_,?_⟩
  · rintro ⟨u,v⟩
    exact no_exchange b.f.ap _ _ a01 [a] (h0.trans (congrArg e u)) (h1.trans (congrArg e v))
  · rintro ⟨u,v⟩
    exact no_exchange b.f.ap _ _ a12 [a] (h1.trans (congrArg e u)) (h2.trans (congrArg e v))
  · rintro ⟨u,v,w⟩
    exact Drehung.no_rotate b.f.ap a01 (h0.trans (congrArg e u))
      (h1.trans (congrArg e v)) (h2.trans (congrArg e w))

theorem no_five (p : Four d π R) (many : 5 ≤ (high R).card)
    (start : (H d R 5).Nonempty) : False := by
  obtain ⟨x,hx⟩ := start
  have hit : (H d R 5).Nonempty := ⟨x,hx⟩
  have eq := le_antisymm (p.early hx) many
  obtain ⟨e,t⟩ := make_timing p eq hit
  obtain ⟨f,b⟩ := t.toLabels.model p
  apply TafelDicht.impossible (A := Occ f)
  refine ⟨b.rules 5 many,t.legal b eq hit,?_⟩
  intro l u h i one cost
  exact (not_lt_of_ge (t.wait i l (b.bound h i one))) cost

end VierRegeln

