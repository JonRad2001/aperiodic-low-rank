import KongWort

namespace Lift
open Classical
noncomputable section

variable {Q A C : Type} {d : DFA Q A} {p : Q → C}

def stueck (w : List A) (i j : Nat) := (w.drop i).take (j-i)
def besuch (d : DFA Q A) (w : List A) (i : Nat) (x : Q) := lauf d (w.take i) x

theorem nachStueck (d : DFA Q A) (w : List A) {i j : Nat} (h : i ≤ j) (x : Q) :
    lauf d (stueck w i j) (besuch d w i x) = besuch d w j x := by
  unfold besuch stueck
  rw [← anhang,← List.take_add,Nat.add_sub_of_le h]

theorem nachRest (d : DFA Q A) (w : List A) (i : Nat) (x : Q) :
    lauf d (w.drop i) (besuch d w i x) = lauf d w x := by
  unfold besuch
  rw [← anhang,List.take_append_drop]

theorem schneide (w : List A) {i j : Nat} (h : i < j) (b : j ≤ w.length) :
    (w.take i ++ w.drop j).length < w.length := by
  rw [List.length_append,List.length_take,List.length_drop]
  omega

theorem kurz (w : List A) {i : Nat} (h : i < w.length) : (w.take i).length < w.length := by
  rw [List.length_take]
  omega

theorem weg [Raum Q] (s : Stark d) {r : Q → Prop} (z : ∃ y, r y) (x : Q) :
    ∃ w, w.length + zahl r ≤ anzahl Q ∧ r (lauf d w x) := by
  have t : ∃ w, r (lauf d w x) := by
    obtain ⟨y,e⟩ := z
    obtain ⟨w,rfl⟩ := s x y
    exact ⟨w,e⟩
  obtain ⟨w,e,h⟩ := kleinste List.length t
  let f (i : Fin w.length) := besuch d w i.val x
  have b : ∀ i, ¬r (f i) := fun i g => Nat.not_le_of_lt (kurz w i.isLt) (h _ g)
  have v : ∀ i j : Fin w.length, i.val < j.val → f i ≠ f j := by
    intro i j ij q
    apply Nat.not_le_of_lt (schneide w ij (Nat.le_of_lt j.isLt))
    apply h
    change besuch d w i.val x = besuch d w j.val x at q
    rw [anhang]
    change r (lauf d _ (besuch d w i.val x))
    rw [q,nachRest]
    exact e
  have a : anzahl (Fin w.length) ≤ zahl (fun y => ¬r y) := by
    apply injLe f (fun i _ => b i)
    intro i j _ _ g
    apply Fin.ext
    have ij : ¬ i.val < j.val := fun k => v i j k g
    have ji : ¬ j.val < i.val := fun k => v j i k g.symm
    omega
  rw [finAnzahl] at a
  have o := komplement r
  exact ⟨w,by omega,e⟩

theorem blockWeg [Raum C] (s : Stark d) (u : Surj p) (b : BlockStabil d p)
    {r : C → Prop} (z : ∃ y, r y) (c : C) :
    ∃ w, w.length + zahl r ≤ anzahl C ∧ ∀ x, p x = c → r (p (lauf d w x)) := by
  obtain ⟨w,h,e⟩ := weg (faktorStark u b s) z c
  refine ⟨w,h,?_⟩
  rintro x rfl
  rwa [← faktorLauf u b]

theorem ziele [Raum Q] {r : Q → Prop} (n : 0 < zahl r) : ∃ x, r x := by
  apply byContradiction
  intro b
  have e := leer (p:=r) (fun x h => b ⟨x,h⟩)
  omega

theorem ohne [Raum Q] {r : Q → Prop} {x : Q} (h : r x) :
    zahl (fun y => r y ∧ y ≠ x) + 1 = zahl r := by
  have e : zahl (fun y => y = x) = 1 := einzig (x:=x) rfl (fun _ z => z)
  rw [← e,← trennung _ _ (fun _ g => g.2)]
  apply extZ
  intro y
  by_cases b : y = x
  · subst y
    simp [h]
  · simp [b]

theorem zweiZeiten {n : Nat} {r : Fin n → Prop} (a : 2 ≤ zahl r) :
    ∃ i j, r i ∧ r j ∧ i.val < j.val := by
  obtain ⟨i,hi,lo⟩ := kleinste Fin.val (ziele (r:=r) (by omega))
  obtain ⟨j,hj,b⟩ := verschieden hi a
  have k := lo j hj
  have d : j.val ≠ i.val := fun e => b (Fin.ext e)
  exact ⟨i,j,hi,hj,by omega⟩

theorem dreiZeiten {n : Nat} {r : Fin n → Prop} (a : 3 ≤ zahl r) :
    ∃ i j k, r i ∧ r j ∧ r k ∧ i.val < j.val ∧ j.val < k.val := by
  obtain ⟨i,hi,lo⟩ := kleinste Fin.val (ziele (r:=r) (by omega))
  have g := ohne hi
  obtain ⟨j,k,⟨hj,b⟩,⟨hk,_⟩,l⟩ :=
    zweiZeiten (r:=fun j => r j ∧ j ≠ i) (by omega)
  have z := lo j hj
  have d : j.val ≠ i.val := fun e => b (Fin.ext e)
  exact ⟨i,j,k,hi,hj,hk,by omega,l⟩

end
end Lift
