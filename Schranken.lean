import FuenfWege

/-!
Mengen erreichbarer unterer Schranken. Literatur und Beweis
in Schranken.md. Das Wachstum wird hier zunächst unabhängig
von der Anzahl der Minimalpunkte durchgeführt.
-/
namespace Schranken
open Bildpaar Atomordnung Hindernis ZweiUnten Fuenf Finset
variable {n k c : ℕ} {d : Aut n k} {π : Fin n → Fin c}
  {R : Fin n → Fin n → Prop} {a : Fin k} {x y z : Fin n}

noncomputable def H (d : Aut n k) (R : Fin n → Fin n → Prop) (t : ℕ) :
    Finset (Fin n) := by
  classical
  exact univ.filter (fun z => ∃ w : List (Fin k), w.length ≤ t ∧ ∀ i, R z (act d w i))

lemma in_H (d : Aut n k) (R : Fin n → Fin n → Prop) (t : ℕ) (z : Fin n) :
    z ∈ H d R t ↔ ∃ w : List (Fin k), w.length ≤ t ∧ ∀ i, R z (act d w i) := by
  classical
  simp only [H,mem_filter,mem_univ,true_and]

structure Flow (d : Aut n k) (π : Fin n → Fin c) (R : Fin n → Fin n → Prop) : Prop where
  f : Failure d
  o : Inside d π R
  dis : Disjoint (L R) (high R)

lemma Flow.space (p : Flow d π R) : (L R).card + (high R).card ≤ n := by
  rw [← card_union_of_disjoint p.dis]
  simpa only [Fintype.card_fin] using card_le_univ (L R ∪ high R)

lemma grow {s t : ℕ} (st : s ≤ t) : H d R s ⊆ H d R t := by
  intro i hi
  obtain ⟨v,hv,one⟩ := (in_H _ _ _ _).mp hi
  exact (in_H _ _ _ _).mpr ⟨v,le_trans hv st,one⟩

lemma Flow.down (p : Flow d π R) {t : ℕ} (h : x ∈ H d R t) (yx : R y x) : y ∈ H d R t := by
  obtain ⟨v,hv,one⟩ := (in_H _ _ _ _).mp h
  exact (in_H _ _ _ _).mpr ⟨v,hv,fun i => p.o.trans _ _ _ yx (one i)⟩

lemma Flow.next (p : Flow d π R) {t : ℕ} (h : x ∈ H d R t) (a : Fin k) :
    d x a ∈ H d R (t+1) := by
  obtain ⟨v,hv,one⟩ := (in_H _ _ _ _).mp h
  refine (in_H _ _ _ _).mpr ⟨v ++ [a],by simpa using hv,?_⟩
  intro i
  rw [append_act]
  exact p.o.stable _ _ _ (one i)

lemma Flow.cap (p : Flow d π R) {t : ℕ} (lt : t < n) (ne : (H d R t).Nonempty) :
    (H d R t).card + (high R).card ≤ t + 1 := by
  have reach (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) : ∃ v, act d v i ∈ high R := by
    obtain ⟨j,hj,_⟩ := p.o.above i
    obtain ⟨v,hv⟩ := p.f.strong i j
    exact ⟨v,hv.symm ▸ hj⟩
  obtain ⟨i,hi,u,hu,hit⟩ := route_set d univ (high R) (subset_univ _)
    (fun _ _ _ => mem_univ _) reach (H d R t) (subset_univ _) ne
  rw [card_univ,Fintype.card_fin] at hu
  obtain ⟨v,hv,one⟩ := (in_H _ _ _ _).mp hi
  by_contra h
  apply p.f.bad
  refine ⟨v ++ u,by rw [List.length_append]; omega,act d u i,?_⟩
  intro j
  rw [append_act]
  exact (high_iff _ _).mp hit _ (stable_act p.o.stable u (one j))

lemma Flow.budget (p : Flow d π R) {t : ℕ} (lt : t < n) :
    (H d R t).card ≤ t + 1 - (high R).card := by
  by_cases ne : (H d R t).Nonempty
  · have := p.cap lt ne
    omega
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    exact Nat.zero_le _

lemma Flow.early (p : Flow d π R) {t : ℕ} (h : z ∈ H d R t) : (high R).card ≤ t := by
  have := p.space
  by_cases lt : t < n
  · have ne : (H d R t).Nonempty := ⟨z,h⟩
    have := p.cap lt ne
    have := card_pos.mpr ne
    omega
  · omega

/-- Jeder echte nichtleere Teil der Minimalpunkte hat einen Ausgang. -/
lemma Flow.exit (p : Flow d π R) (F : Finset (Fin n)) (ne : F.Nonempty)
    (sub : F ⊆ L R) (lt : F.card < (L R).card) :
    ∃ i ∈ F, ∃ a : Fin k, ∃ j ∈ L R, j ∉ F ∧ R j (d i a) := by
  by_contra! h
  have follow (w : List (Fin k)) (x y) (hx : x ∈ F) (xy : R x y) :
      ∃ z ∈ F, R z (act d w y) := by
    induction w generalizing x y with
    | nil => exact ⟨x,hx,xy⟩
    | cons l w ih =>
      obtain ⟨i,hi,le⟩ := p.o.dual.above (d x l)
      have mem : i ∈ F := by
        by_contra out
        exact h x hx l i hi out le
      exact ih i (d y l) mem (p.o.trans _ _ _ le (p.o.stable l _ _ xy))
  obtain ⟨x,hx⟩ := ne
  have back : L R ⊆ F := by
    intro y hy
    obtain ⟨v,hv⟩ := p.f.strong x y
    obtain ⟨z,hz,le⟩ := follow v x x hx (p.o.refl _)
    rw [hv] at le
    have eq := (high_iff (rev R) _).mp hy z le
    exact eq ▸ hz
  exact lt.ne (congrArg card (Subset.antisymm sub back))

lemma Flow.rise (p : Flow d π R) (t : ℕ) (ne : (H d R t ∩ L R).Nonempty)
    (lt : (H d R t ∩ L R).card < (L R).card) :
    (H d R t ∩ L R).card < (H d R (t+1) ∩ L R).card := by
  obtain ⟨i,hi,b,j,hj,out,le⟩ := p.exit _ ne inter_subset_right lt
  have mem := p.down (p.next (mem_inter.mp hi).1 b) le
  apply card_lt_card
  refine ⟨inter_subset_inter (grow (Nat.le_succ _)) (Subset.refl _),?_⟩
  intro sub
  exact out (sub (mem_inter.mpr ⟨mem,hj⟩))

lemma Flow.full (p : Flow d π R) (start : (H d R (high R).card).Nonempty)
    (j : ℕ) (lt : j < (L R).card) :
    H d R ((high R).card+j) ⊆ L R ∧ (H d R ((high R).card+j)).card = j+1 := by
  have cap (u : ℕ) (hu : u < (L R).card) :
      (H d R ((high R).card+u)).card ≤ u+1 := by
    have := p.space
    have := p.budget (t := (high R).card+u) (by omega)
    omega
  have many (u : ℕ) (hu : u < (L R).card) :
      u+1 ≤ (H d R ((high R).card+u) ∩ L R).card := by
    induction u with
    | zero =>
      obtain ⟨x,hx⟩ := start
      obtain ⟨m,hm,le⟩ := p.o.dual.above x
      exact card_pos.mpr ⟨m,mem_inter.mpr ⟨p.down hx le,hm⟩⟩
    | succ u ih =>
      have old := ih (by omega)
      have ub := le_trans (card_le_card (inter_subset_left :
        H d R ((high R).card+u) ∩ L R ⊆ _)) (cap u (by omega))
      have step := p.rise ((high R).card+u) (card_pos.mp (by omega)) (by omega)
      exact le_trans (Nat.succ_le_succ old) step
  have sub : H d R ((high R).card+j) ∩ L R ⊆ H d R ((high R).card+j) := inter_subset_left
  have eq := eq_of_subset_of_card_le sub (le_trans (cap j lt) (many j lt))
  have lb := le_trans (many j lt) (card_le_card sub)
  exact ⟨fun i hi => (mem_inter.mp (eq.symm ▸ hi :
    i ∈ H d R ((high R).card+j) ∩ L R)).2,le_antisymm (cap j lt) lb⟩

structure Four (d : Aut n k) (π : Fin n → Fin c) (R : Fin n → Fin n → Prop) : Prop
    extends Flow d π R where
  four : (L R).card = 4
  many : 4 ≤ (high R).card

lemma Four.eight (p : Four d π R) : 8 ≤ n := by
  have := p.space
  have := p.four
  have := p.many
  omega

lemma Four.of_basis {E : Fin n → Fin n → Prop} (b : Basis d a π E R)
    (four : (L R).card = 4) (many : 4 ≤ (high R).card) : Four d π R := by
  refine ⟨⟨b.f,b.ord,?_⟩,four,many⟩
  apply disjoint_left.mpr
  intro x h g
  obtain ⟨y,ey,ne⟩ := b.p.no_singleton b.f x
  have pass (i j) (_ : E x i) (_ : E x j) (ij : R i j) : x = i ↔ x = j := by
    constructor
    · intro e
      subst i
      exact ((high_iff R _).mp g _ ij).symm
    · intro e
      subst j
      exact ((high_iff (rev R) _).mp h _ ij).symm
  exact ne ((block_joined b.atom b.o x (fun i => x = i) pass x y (b.p.eqv.refl _) ey).mp rfl)

end Schranken

