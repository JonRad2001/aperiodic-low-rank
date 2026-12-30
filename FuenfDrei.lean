import FuenfKlein

/-!
Der Fall mit drei gemeinsamen Nachbarn. Zwei Wörter genügen,
sobald die Summe ihrer Kosten in das verfügbare Budget passt.
-/
namespace Fuenf
open Bildpaar Atomordnung Hindernis ZweiUnten Finset
variable {n k c : ℕ} {d : Aut n k} {π : Fin n → Fin c}
  {E R : Fin n → Fin n → Prop} {a : Fin k} {x z : Fin n}
variable {Y W : Fin n} {C : Finset (Fin n)}
variable {y : Fin n}

lemma Wide.pay_three (b : Wide d a π E R Y W C) (eq : C = B d a R)
    (t : Drehung.Triple C x y z) (v u : List (Fin k))
    (vlen : v.length + 3 ≤ (L R).card) (ulen : u.length + 3 ≤ (L R).card)
    (pay : v.length + u.length + 4 ≤ (high R).card)
    (hit : act d (v ++ [a]) x = z) (move : act d (u ++ [a]) y ≠ y) : False := by
  have kv : Drehung.Keeps d (v ++ [a]) C := fun _ h => b.step h v vlen
  have ku : Drehung.Keeps d (u ++ [a]) C := fun _ h => b.step h u ulen
  obtain ⟨h,hh,r,same⟩ := Drehung.combine t b.f.ap kv ku
    (fun e => t.pr (e.symm.trans hit)) move (.inl hit)
  simp only [List.length_append,List.length_singleton] at hh
  apply b.lower h (by omega) r
  intro i hi
  rw [same _ (eq.symm ▸ hi)]
  exact b.o.refl _

lemma Wide.big_fiber (b : Wide d a π E R Y W C) (eq : C = B d a R)
    (t : Drehung.Triple C x y z) (big : (L R).card < (fiber d a R z).card + 3) : False := by
  have large := b.large
  have huge := b.huge
  have sum := fiber_three d a R t.pq t.pr t.qr
  have px := fiber_pos b.ord (b.member t.left).1
  have pz := fiber_pos b.ord (b.member t.right).1
  obtain ⟨v,hv,i,hi,hit⟩ := visit_pre b.toBasis {z} (card_pos.mp pz) x
  change v.length + (fiber d a R z).card ≤ (L R).card at hv
  have iz := mem_singleton.mp hi
  subst i
  have hz := b.step t.left v (by omega)
  have zmem := ((extremal_iff _ _ _).mp (b.member t.right).1).1
  have e := (b.bot _ (b.member hz).1 _ zmem hit).symm
  obtain ⟨u,hu,move⟩ := b.change t.mid (by omega)
  exact b.pay_three eq t v u (by omega) (by omega) (by omega) e move

lemma Wide.other_mover (b : Wide d a π E R Y W C) (eq : C = B d a R)
    (t : Drehung.Triple C x y z)
    (xsmall : (fiber d a R x).card + 3 ≤ (L R).card)
    (ysmall : (fiber d a R y).card + 3 ≤ (L R).card)
    (pay : (fiber d a R x).card + (fiber d a R y).card + 4 ≤ (high R).card)
    (v : List (Fin k)) (hv : v.length ≤ (fiber d a R x).card)
    (hit : act d (v ++ [a]) x = z) : False := by
  obtain ⟨u,hu,move⟩ := b.change t.mid ysmall
  exact b.pay_three eq t v u (by omega) (by omega) (by omega) hit move

lemma Wide.weighted (b : Wide d a π E R Y W C) (eq : C = B d a R)
    (t : Drehung.Triple C x y z)
    (xy : (fiber d a R x).card ≤ (fiber d a R y).card)
    (xz : (fiber d a R x).card ≤ (fiber d a R z).card) : False := by
  have large := b.large
  have many := b.many
  have sum := fiber_three d a R t.pq t.pr t.qr
  have py := fiber_pos b.ord (b.member t.mid).1
  have pz := fiber_pos b.ord (b.member t.right).1
  by_cases ys : (fiber d a R y).card + 3 ≤ (L R).card
  · by_cases zs : (fiber d a R z).card + 3 ≤ (L R).card
    · have xs : (fiber d a R x).card + 3 ≤ (L R).card := by omega
      obtain ⟨v,hv,moved⟩ := b.change t.left xs
      rcases ((t.items _).mp (b.step t.left v (by omega))).resolve_left moved with h | h
      · exact b.other_mover eq t.swap xs zs (by omega) v hv h
      · exact b.other_mover eq t xs ys (by omega) v hv h
    · exact b.big_fiber eq t (by omega)
  · exact b.big_fiber eq t.swap (by omega)

theorem Wide.three_case (b : Wide d a π E R Y W C) (card : C.card = 3) : False := by
  have eq := eq_of_subset_of_card_le (show C ⊆ B d a R from fun _ h => (b.member h).1)
    (by rw [card,b.three])
  obtain ⟨x,y,z,xy,xz,yz,set⟩ := card_eq_three.mp card
  have t : Drehung.Triple C x y z := by
    refine ⟨xy,xz,yz,?_⟩
    intro i
    rw [set,mem_insert,mem_insert,mem_singleton]
  rcases le_total (fiber d a R x).card (fiber d a R y).card with p | p
  · rcases le_total (fiber d a R x).card (fiber d a R z).card with q | q
    · exact b.weighted eq t p q
    · exact b.weighted eq t.swap.flip q (le_trans q p)
  · rcases le_total (fiber d a R y).card (fiber d a R z).card with q | q
    · exact b.weighted eq t.flip p q
    · exact b.weighted eq t.swap.flip (le_trans q p) q

theorem Wide.impossible (b : Wide d a π E R Y W C) : False := by
  have sub : C ⊆ B d a R := fun _ h => (b.member h).1
  have le := card_le_card sub
  have nb := b.three
  have pos := card_pos.mpr b.neC
  rcases show C.card = 1 ∨ C.card = 2 ∨ C.card = 3 by omega with one | two | three
  · obtain ⟨z,eq⟩ := card_eq_one.mp one
    exact b.one eq
  · exact b.two_case two
  · exact b.three_case three

/-- Nur der Fall mit genau vier globalen Minimalpunkten bleibt übrig. -/
theorem Basis.four_only (b : Basis d a π E R)
    (orient : (L R).card ≤ (high R).card) : (L R).card = 4 := by
  have lo : 4 ≤ (L R).card := VierRang.four_minima b.f b.atom b.p b.o orient
  by_contra neq
  have large : 5 ≤ (L R).card := by omega
  have nt : (B d a R).card ≠ 2 := b.no_two large orient
  have many : 2 ≤ (B d a R).card := b.dual.two
  have upper := b.two
  have count : (B d a R).card + (extremal R (Img d a)).card ≤ 5 := b.extrema_count
  obtain ⟨Y,W,s⟩ := b.flat (by omega)
  exact Wide.impossible (show Wide d a π E R Y W (common d a R Y W) from
    ⟨s,large,s.spread large orient,rfl⟩)

end Fuenf

