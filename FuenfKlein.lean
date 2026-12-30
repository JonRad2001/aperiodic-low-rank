import FuenfOben
import Drehung

/-!
Ein oder zwei gemeinsame Nachbarn in FuenfRang.md.
-/
namespace Fuenf
open Bildpaar Atomordnung Hindernis ZweiUnten Finset
variable {n k c : ℕ} {d : Aut n k} {π : Fin n → Fin c}
  {E R : Fin n → Fin n → Prop} {a : Fin k} {x z : Fin n}
variable {Y W : Fin n} {C : Finset (Fin n)}
variable {y : Fin n}

/-- Ein einziger gemeinsamer Nachbar bleibt bei kurzen Wegen fest. -/
lemma Wide.fixed (b : Wide d a π E R Y W C) (eq : C = {z})
    (v : List (Fin k)) (len : v.length ≤ 2) : act d (v ++ [a]) z = z := by
  have large := b.large
  have hz : z ∈ C := by rw [eq]; exact mem_singleton_self _
  have mem := b.step hz v (by omega)
  rw [eq] at mem
  exact mem_singleton.mp mem

lemma Wide.lower3 (b : Wide d a π E R Y W C)
    (t : Drehung.Triple (B d a R) x y z) (h : List (Fin k))
    (cost : h.length ≤ 5) (xh : R z (act d h x)) (yh : R z (act d h y))
    (zh : R z (act d h z)) : False := by
  have := b.huge
  apply b.lower h (by omega) z
  intro i hi
  rcases (t.items _).mp hi with rfl | rfl | rfl
  · exact xh
  · exact yh
  · exact zh

lemma Wide.one_fast (b : Wide d a π E R Y W C) (eq : C = {z})
    (t : Drehung.Triple (B d a R) x y z)
    (v : List (Fin k)) (len : v.length ≤ 1) (hit : R z (act d (v ++ [a]) x)) :
    False := by
  let f := v ++ [a]
  have pay : f.length ≤ 2 := by simp only [f,List.length_append,List.length_singleton]; omega
  have fz : act d f z = z := b.fixed eq v (by omega)
  by_cases good : R z (act d f y)
  · exact b.lower3 t f (by omega) hit good (by rw [fz]; exact b.o.refl _)
  have hz : z ∈ C := by rw [eq]; simp
  obtain ⟨_,zy,zw⟩ := b.member hz
  have bot : act d f y ∈ B d a R := by
    rcases b.tier _ (land d a v y) with l | h | h
    · exact l
    · exact (good (show R z (act d (v ++ [a]) y) by rw [h]; exact zy)).elim
    · exact (good (show R z (act d (v ++ [a]) y) by rw [h]; exact zw)).elim
  have go (g : List (Fin k)) (hg : g.length ≤ 3) (gz : act d g z = z)
      (yg : R z (act d g (act d f y))) : False := by
    apply b.lower3 t (f ++ g) (by rw [List.length_append]; omega)
    · rw [append_act]
      have h := stable_act b.o.stable g hit
      rwa [gz] at h
    · rwa [append_act]
    · rw [append_act,fz,gz]
      exact b.o.refl _
  rcases (t.items _).mp bot with e | e | e
  · exact go f (by omega) fz (by rw [e]; exact hit)
  · obtain ⟨u,hu,i,hi,ih⟩ := b.enter y
    have := b.pre_size
    have hu' : u.length ≤ 2 := by omega
    rw [eq,mem_singleton] at hi
    subst i
    exact go (u ++ [a]) (by simp only [List.length_append,List.length_singleton]; omega)
      (b.fixed eq u hu') (by rw [e]; exact ih)
  · exact good (by rw [e]; exact b.o.refl _)

lemma Wide.one (b : Wide d a π E R Y W C) (eq : C = {z}) : False := by
  have hz : z ∈ C := by rw [eq]; simp
  have hzB := (b.member hz).1
  have card : ((B d a R).erase z).card = 2 := by rw [card_erase_of_mem hzB,b.three]
  obtain ⟨x,y,xy,set⟩ := card_eq_two.mp card
  have nxz : x ≠ z := (mem_erase.mp (show x ∈ (B d a R).erase z by rw [set]; simp)).1
  have nyz : y ≠ z := (mem_erase.mp (show y ∈ (B d a R).erase z by rw [set]; simp)).1
  have t : Drehung.Triple (B d a R) x y z := by
    refine ⟨xy,nxz,nyz,?_⟩
    intro i
    by_cases same : i = z
    · subst i
      exact iff_of_true hzB (.inr (.inr rfl))
    have iff : i ∈ (B d a R).erase z ↔ i = x ∨ i = y := by
      rw [set,mem_insert,mem_singleton]
    simpa only [mem_erase,ne_eq,same,not_false_eq_true,true_and,or_false] using iff
  have := b.pre_size
  have := b.large
  rcases visit_two b.toBasis C (card_pos.mp (by omega)) x y with
    ⟨v,hv,i,hi,xi,yi⟩ | ⟨v,hv,i,hi,hit⟩
  · rw [eq,mem_singleton] at hi
    subst i
    exact b.lower3 t (v ++ [a]) (by simp only [List.length_append,List.length_singleton]; omega)
      xi yi (by rw [b.fixed eq v (by omega)]; exact b.o.refl _)
  · rw [eq,mem_singleton] at hi
    subst i
    rcases hit with h | h
    · exact b.one_fast eq t v (by omega) h
    · exact b.one_fast eq t.flip v (by omega) h

lemma Wide.two_small (b : Wide d a π E R Y W C) (eq : C = {x,z}) (ne : x ≠ z)
    (small : (fiber d a R x).card ≤ (fiber d a R z).card) : False := by
  have pair : (fiber d a R x).card + (fiber d a R z).card = (pre d a R C).card := by
    rw [eq]
    exact fiber_pair d a R ne
  have prele := card_le_card (pre_sub d a R C)
  have prege := b.pre_size
  have large := b.large
  have many := b.many
  have hx : x ∈ C := by rw [eq]; simp
  have hz : z ∈ C := by rw [eq]; simp
  have bound : (fiber d a R x).card + 3 ≤ (L R).card := by omega
  obtain ⟨v,hv,moved⟩ := b.change hx bound
  let f := v ++ [a]
  have fx : act d f x = z := by
    have u := b.step hx v (by omega)
    rw [eq,mem_insert,mem_singleton] at u
    exact u.resolve_left moved
  have fz : act d f z = z := by
    have u := b.step hz v (by omega)
    rw [eq,mem_insert,mem_singleton] at u
    exact u.resolve_left (fun e => no_exchange b.f.ap x z ne f fx e)
  have same (i) (hi : i ∈ C) : act d f i = z := by
    rw [eq,mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact fx
    · exact fz
  have sub : C ⊆ B d a R := fun _ h => (b.member h).1
  have other : (B d a R \ C).card = 1 := by
    rw [card_sdiff_of_subset sub,b.three,eq,card_pair ne]
  obtain ⟨y,ey⟩ := card_eq_one.mp other
  obtain ⟨u,hu,j,hj,ready⟩ := b.enter y
  let g := u ++ [a]
  have cost : (g ++ f).length + 2 ≤ (high R).card := by
    simp only [g,f,List.length_append,List.length_singleton]
    omega
  apply b.lower (g ++ f) cost z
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

theorem Wide.two_case (b : Wide d a π E R Y W C) (two : C.card = 2) : False := by
  obtain ⟨x,z,ne,eq⟩ := card_eq_two.mp two
  rcases le_total (fiber d a R x).card (fiber d a R z).card with h | h
  · exact b.two_small eq ne h
  · exact b.two_small (by rw [eq,pair_comm]) ne.symm h

end Fuenf

