import FuenfRandEins

/-! Zwei oder drei gemeinsame Nachbarn im Vierminimafall. -/
namespace Fuenf
open Bildpaar Atomordnung Hindernis ZweiUnten Finset
variable {n k c : ℕ} {d : Aut n k} {π : Fin n → Fin c}
  {E R : Fin n → Fin n → Prop} {a : Fin k} {x z : Fin n}
variable {Y W : Fin n} {C : Finset (Fin n)}
open Schranken VierRegeln
variable {y : Fin n}

lemma Edge.pre_three (b : Edge d a π E R Y W C) (hx : x ∈ C) (hz : z ∈ C) (ne : x ≠ z) :
    3 ≤ (pre d a R C).card := by
  by_contra few
  have count := card_sdiff_of_subset (pre_sub d a R C)
  rw [b.four] at count
  obtain ⟨v,hv,t,ht,hit⟩ := b.from_two (b.member hx).1 (b.member hz).1 ne
    (L R \ pre d a R C) sdiff_subset (by omega)
  obtain ⟨inL,out⟩ := mem_sdiff.mp ht
  apply out
  refine (pre_iff _ _ _ _ _).mpr ⟨inL,?_⟩
  rcases hit with h | h
  · have mem := b.step hx v hv
    have e := b.bot _ (b.member mem).1 _ (in_img _ _ _) h
    exact e.symm ▸ mem
  · have mem := b.step hz v hv
    have e := b.bot _ (b.member mem).1 _ (in_img _ _ _) h
    exact e.symm ▸ mem

lemma Edge.two_small (b : Edge d a π E R Y W C) (eq : C = {x,z}) (ne : x ≠ z)
    (small : (fiber d a R x).card ≤ (fiber d a R z).card) : False := by
  have hx : x ∈ C := by rw [eq]; simp
  have hz : z ∈ C := by rw [eq]; simp
  have sub : C ⊆ B d a R := fun _ h => (b.member h).1
  have other : (B d a R \ C).card = 1 := by
    rw [card_sdiff_of_subset sub,b.three,eq,card_pair ne]
  obtain ⟨y,ey⟩ := card_eq_one.mp other
  have ym : y ∈ B d a R \ C := by rw [ey]; simp
  have xy : x ≠ y := fun e => (mem_sdiff.mp ym).2 (e ▸ hx)
  have zy : z ≠ y := fun e => (mem_sdiff.mp ym).2 (e ▸ hz)
  have count := fiber_three d a R ne xy zy
  rw [b.four] at count
  have py := fiber_pos b.ord (mem_sdiff.mp ym).1
  obtain ⟨v,hv,moved⟩ := b.change (b.member hx).1 (by omega)
  let f := v ++ [a]
  have fx : act d f x = z := by
    have h := b.step hx v hv
    rw [eq,mem_insert,mem_singleton] at h
    exact h.resolve_left moved
  have fz : act d f z = z := by
    have h := b.step hz v hv
    rw [eq,mem_insert,mem_singleton] at h
    exact h.resolve_left (fun e => no_exchange b.f.ap x z ne f fx e)
  have same (i) (hi : i ∈ C) : act d f i = z := by
    rw [eq,mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact fx
    · exact fz
  have big := b.pre_three hx hz ne
  obtain ⟨u,hu,j,hj,ready⟩ := visit_pre b.toBasis C (card_pos.mp (by omega)) y
  rw [b.four] at hu
  let g := u ++ [a]
  have cost : (g ++ f).length ≤ 4 := by
    simp only [g,f,List.length_append,List.length_singleton]
    omega
  apply b.finish (g ++ f) cost z
  intro i hi
  rw [append_act]
  by_cases ic : i ∈ C
  · have one := same _ (b.step ic u (by omega))
    change act d f (act d g i) = z at one
    rw [one]
    exact b.o.refl _
  · have one : i = y := mem_singleton.mp (ey ▸ (mem_sdiff.mpr ⟨hi,ic⟩ : i ∈ B d a R \ C))
    subst i
    have h := stable_act b.o.stable f ready
    rwa [same j hj] at h

theorem Edge.two_case (b : Edge d a π E R Y W C) (two : C.card = 2) : False := by
  obtain ⟨x,z,ne,eq⟩ := card_eq_two.mp two
  rcases le_total (fiber d a R x).card (fiber d a R z).card with h | h
  · exact b.two_small eq ne h
  · exact b.two_small (by rw [eq,pair_comm]) ne.symm h

lemma Edge.other_mover (b : Edge d a π E R Y W C) (eq : C = B d a R)
    (t : Drehung.Triple C x y z) (v : List (Fin k)) (hv : v.length ≤ 1)
    (hit : act d (v ++ [a]) x = z) (small : (fiber d a R y).card ≤ 1) : False := by
  obtain ⟨u,hu,move⟩ := b.change (b.member t.mid).1 small
  have kv : Drehung.Keeps d (v ++ [a]) C := fun _ h => b.step h v hv
  have ku : Drehung.Keeps d (u ++ [a]) C := fun _ h => b.step h u hu
  obtain ⟨h,hh,r,same⟩ := Drehung.combine t b.f.ap kv ku
    (fun e => t.pr (e.symm.trans hit)) move (.inl hit)
  simp only [List.length_append,List.length_singleton] at hh
  apply b.finish h (by omega) r
  intro i hi
  rw [same _ (eq.symm ▸ hi)]
  exact b.o.refl _

lemma Edge.big_fiber (b : Edge d a π E R Y W C) (eq : C = B d a R)
    (t : Drehung.Triple C x y z) (many : 2 ≤ (fiber d a R z).card) : False := by
  have sum := fiber_three d a R t.pq t.pr t.qr
  rw [b.four] at sum
  have px := fiber_pos b.ord (b.member t.left).1
  have py := fiber_pos b.ord (b.member t.mid).1
  obtain ⟨v,hv,i,hi,hit⟩ := b.from_two (b.member t.left).1 (b.member t.mid).1 t.pq
    (fiber d a R z) (pre_sub _ _ _ _) many
  have iz := ((fiber_iff _ _ _ _ _).mp hi).2
  rw [iz] at hit
  have zmem := ((extremal_iff _ _ _).mp (b.member t.right).1).1
  rcases hit with h | h
  · have u := b.step t.left v hv
    exact b.other_mover eq t v hv (b.bot _ (b.member u).1 _ zmem h).symm (by omega)
  · have u := b.step t.mid v hv
    exact b.other_mover eq t.flip v hv (b.bot _ (b.member u).1 _ zmem h).symm (by omega)

theorem Edge.three_case (b : Edge d a π E R Y W C) (card : C.card = 3) : False := by
  have eq := eq_of_subset_of_card_le (show C ⊆ B d a R from fun _ h => (b.member h).1)
    (by rw [card,b.three])
  obtain ⟨x,y,z,xy,xz,yz,set⟩ := card_eq_three.mp card
  have t : Drehung.Triple C x y z := by
    refine ⟨xy,xz,yz,?_⟩
    intro i
    rw [set,mem_insert,mem_insert,mem_singleton]
  by_cases highz : 2 ≤ (fiber d a R z).card
  · exact b.big_fiber eq t highz
  by_cases highy : 2 ≤ (fiber d a R y).card
  · exact b.big_fiber eq t.swap highy
  by_cases highx : 2 ≤ (fiber d a R x).card
  · exact b.big_fiber eq t.flip.swap highx
  obtain ⟨v,hv,move⟩ := b.change (b.member t.left).1 (by omega)
  rcases ((t.items _).mp (b.step t.left v hv)).resolve_left move with h | h
  · exact b.other_mover eq t.swap v hv h (by omega)
  · exact b.other_mover eq t v hv h (by omega)

theorem Edge.impossible (b : Edge d a π E R Y W C) : False := by
  have sub : C ⊆ B d a R := fun _ h => (b.member h).1
  have le := card_le_card sub
  have nb := b.three
  have pos := card_pos.mpr (show C.Nonempty from b.eq.symm ▸ b.has_common)
  rcases show C.card = 1 ∨ C.card = 2 ∨ C.card = 3 by omega with one | two | three
  · obtain ⟨z,eq⟩ := card_eq_one.mp one
    exact b.one eq
  · exact b.two_case two
  · exact b.three_case three

lemma Basis.no_four (b : Basis d a π E R) (four : (L R).card = 4)
    (orient : (L R).card ≤ (high R).card) : False := by
  have up : 4 ≤ (high R).card := by omega
  have cc := Four.of_basis b four up
  by_cases two : (B d a R).card = 2
  · obtain ⟨x,z,s⟩ := b.pair two
    obtain ⟨p,hp,px⟩ := b.ord.dual.above x
    obtain ⟨q,hq,qz⟩ := b.ord.dual.above z
    apply no_target (a := a) cc hp hq
    intro i
    rcases s.cover _ (in_img d a i) with h | h
    · exact .inl (b.o.trans _ _ _ px h)
    · exact .inr (b.o.trans _ _ _ qz h)
  have lo : 2 ≤ (B d a R).card := b.dual.two
  have hi := b.two
  have count : (B d a R).card + (extremal R (Img d a)).card ≤ 5 := b.extrema_count
  obtain ⟨Y,W,s⟩ := b.flat (by omega)
  by_cases many : 5 ≤ (high R).card
  · exact Edge.impossible (show Edge d a π E R Y W (common d a R Y W) from
      ⟨s,four,many,rfl⟩)
  · have space := cc.space
    exact b.f.bad (ZweiUnten.short_reset s.shape b.ord.dual b.f.strong b.f.ap
      up (show (high R).card ≤ (L R).card by omega)
      (show (high R).card + (L R).card ≤ n by omega))

end Fuenf

