import VierProjektion

/-!
Übertragung der Zyklusregel auf eine beliebige Nummerierung der vier
Minimalpunkte. Auch eine echte Teilmenge eines Zyklus genügt.
-/
namespace VierRegeln
open Bildpaar Atomordnung Hindernis ZweiUnten Fuenf Schranken Finset
variable {n k c : ℕ} {d : Aut n k} {π : Fin n → Fin c} {R : Fin n → Fin n → Prop}
  {f : Fin k → Row} {e : I → Fin n}

noncomputable def around (g : Fin n → Fin n) (x : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter (fun y => ∃ j : ℕ, g^[j] x = y)

lemma around_iff (g : Fin n → Fin n) (x y : Fin n) :
    y ∈ around g x ↔ ∃ j : ℕ, g^[j] x = y := by
  classical
  simp only [around,mem_filter,mem_univ,true_and]

lemma orbit_made (a : Fin k) (g : Fin n → Fin n) (x : Fin n) (hx : x ∈ L R)
    (low : ∀ i, g i ∈ L R) (below : ∀ i, R (g i) (d i a))
    (loop : ∃ t : ℕ, 1 ≤ t ∧ g^[t] x = x) : Orbit d R a (around g x) g := by
  obtain ⟨t,ht,eq⟩ := loop
  have mul (m : ℕ) : g^[m*t] x = x := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul,Function.iterate_add_apply,eq,ih]
  refine ⟨?_,?_,fun i _ => below i,?_⟩
  · intro y hy
    obtain ⟨m,rfl⟩ := (around_iff _ _ _).mp hy
    cases m with
    | zero => exact hx
    | succ m =>
      rw [Function.iterate_succ_apply']
      exact low _
  · intro y hy
    obtain ⟨m,rfl⟩ := (around_iff _ _ _).mp hy
    exact (around_iff _ _ _).mpr ⟨m+1,Function.iterate_succ_apply' _ _ _⟩
  · intro y hy z hz
    obtain ⟨i,rfl⟩ := (around_iff _ _ _).mp hy
    obtain ⟨j,rfl⟩ := (around_iff _ _ _).mp hz
    have le : i+1 ≤ (i+1)*t := Nat.le_mul_of_pos_right _ ht
    refine ⟨j+(i+1)*t-i,by omega,?_⟩
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega),Function.iterate_add_apply,mul]

lemma Cyclic.members {r u : Row} {x : I} (h : Cyclic r u x) : ∀ i, runs r x (read u i) :=
  all4 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

lemma Model.choose_label (b : Model d π R e f) (x : Fin n) : ∃ i, R (e i) x := by
  obtain ⟨z,hz,le⟩ := b.o.dual.above x
  obtain ⟨i,rfl⟩ := b.all z hz
  exact ⟨i,le⟩

lemma Model.cycle {l : ℕ} {u r : Row} (b : Model d π R e f)
    (h : Seen (Occ f) l u) (hr : Occ f r) (x : I) (cy : Cyclic r u x)
    (pay : l ≤ (high R).card) : False := by
  choose q le using b.choose_label
  obtain ⟨a,ha⟩ := hr
  have back (i) : q (e i) = i :=
    b.inj ((high_iff (rev R) _).mp (b.mem i) _ (le _))
  let g (j : Fin n) := e (read r (q j))
  have ge (i) : g (e i) = e (read r i) := by simp only [g,back]
  have lt (i) : R (g i) (d i a) := by
    unfold g
    rw [← ha]
    exact b.o.trans _ _ _ (b.proj a (q i)) (b.o.stable a _ _ (le i))
  have one : g (e x) ≠ e x := by
    rw [ge]
    exact fun eq => cy.1 (b.inj eq)
  have loop : ∃ t : ℕ, 1 ≤ t ∧ g^[t] (e x) = e x := by
    rcases cy.2.1 with h2 | h3 | h4
    · exact ⟨2,by decide,by
        change g (g (e x)) = _
        simp only [g,back,h2]⟩
    · exact ⟨3,by decide,by
        change g (g (g (e x))) = _
        simp only [g,back,h3]⟩
    · exact ⟨4,by decide,by
        change g (g (g (g (e x)))) = _
        simp only [g,back,h4]⟩
  let C := around g (e x)
  have in0 : e x ∈ C := (around_iff _ _ _).mpr ⟨0,rfl⟩
  have in1 : g (e x) ∈ C := (around_iff _ _ _).mpr ⟨1,rfl⟩
  have big : 2 ≤ C.card := by
    by_contra few
    exact one (card_le_one.mp (by omega : C.card ≤ 1) _ in1 _ in0)
  have orb : Orbit d R a C g := orbit_made _ _ _ (b.mem x) (fun _ => b.mem _) lt loop
  have inside (i) : e (read u i) ∈ C := by
    rcases cy.members i with h0 | h1 | h2 | h3
    · rw [h0]
      exact in0
    · rw [h1,← ge]
      exact in1
    · rw [h2,← ge,← ge]
      exact orb.step _ in1
    · rw [h3,← ge,← ge,← ge]
      exact orb.step _ (orb.step _ in1)
  obtain ⟨w,hw,atw⟩ := h.actual
  refine orb.barrier b.toFlow big (w := w) ?_ (hw ▸ pay)
  intro j
  have under := b.lower w (q j) j (le j)
  rw [atw] at under
  exact ⟨_,inside _,under⟩

theorem Model.rules (b : Model d π R e f) (m : ℕ) (bound : m ≤ (high R).card) :
    Rules (Occ f) m := by
  refine ⟨b.leaves_cut,?_,?_,?_⟩
  · intro l u h i eq lt
    exact (not_lt_of_ge (le_trans bound (b.early (b.bound h i eq)))) lt
  · intro l u t v hu hv i j eu ev ne cl ct
    exact b.unique hu hv i j eu ev ne (le_trans cl bound) (le_trans ct bound)
  · intro l u r h hr x cy pay
    exact b.cycle h hr x cy (le_trans pay bound)

lemma Labels.make (four : (L R).card = 4) (inj : Function.Injective e)
    (mem : ∀ i, e i ∈ L R) : Labels R e := by
  have sub : univ.image e ⊆ L R := by
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem i
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ inj,card_univ,four]
    exact le_of_eq (Fintype.card_fin 4).symm)
  refine ⟨inj,mem,?_⟩
  intro x hx
  obtain ⟨i,_,v⟩ := mem_image.mp (eq.symm ▸ hx : x ∈ univ.image e)
  exact ⟨i,v⟩

lemma Labels.selector (h : Labels R e) (b : Flow d π R) (a : Fin k) (i : I) :
    ∃ j, R (e j) (d (e i) a) := by
  obtain ⟨x,hx,le⟩ := b.o.dual.above (d (e i) a)
  obtain ⟨j,rfl⟩ := h.all _ hx
  exact ⟨j,le⟩

lemma Labels.model (h : Labels R e) (b : Four d π R) :
    ∃ f, Model d π R e f := by
  choose t ht using h.selector b.toFlow
  let f (a) : Row := ⟨t a 0,t a 1,t a 2,t a 3⟩
  exact ⟨f,b,h,fun a => all4 (ht a 0) (ht a 1) (ht a 2) (ht a 3)⟩

end VierRegeln

