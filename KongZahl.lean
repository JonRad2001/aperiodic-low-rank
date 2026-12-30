import ProjektionTypen

/- Kleines Zählwerkzeug ohne Bibliotheksannahmen über Kongruenzen. -/
namespace Lift
open Classical
noncomputable section

class Raum (X : Type) : Prop where
  fin : Minima.Endlich X

instance (n : Nat) : Raum (Fin n) := ⟨Minima.endlichFin n⟩
instance {X Y : Type} [Raum X] [Raum Y] : Raum (X × Y) :=
  ⟨Minima.endlichProd Raum.fin Raum.fin⟩

variable {X Y : Type}

theorem kleinste {p : X → Prop} (d : X → Nat) (e : ∃ x, p x) :
    ∃ x, p x ∧ ∀ y, p y → d x ≤ d y := by
  obtain ⟨x,h⟩ := e
  suffices ∀ n : Nat, ∀ z, p z → d z = n → ∃ x, p x ∧ ∀ y, p y → d x ≤ d y from
    this _ x h rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z hz zn
    by_cases b : ∃ y, p y ∧ d y < n
    · obtain ⟨y,hy,l⟩ := b
      exact ih _ l y hy rfl
    · exact ⟨z,hz,fun y hy => zn ▸ Nat.le_of_not_gt (fun l => b ⟨y,hy,l⟩)⟩

theorem duplikatfrei (l : List X) : ∃ k : List X, k.Nodup ∧ ∀ x, x ∈ k ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons x l ih =>
    obtain ⟨k,h,e⟩ := ih
    by_cases b : x ∈ k
    · refine ⟨k,h,fun y => ⟨fun z => List.mem_cons.mpr (.inr ((e _).mp z)),?_⟩⟩
      intro z
      rcases List.mem_cons.mp z with rfl|a
      · exact b
      · exact (e _).mpr a
    · exact ⟨x::k,List.nodup_cons.mpr ⟨b,h⟩,fun y => by simp [e]⟩

theorem listeEx (X : Type) [Raum X] : ∃ l : List X, l.Nodup ∧ ∀ x, x ∈ l := by
  obtain ⟨l,h⟩ := (Raum.fin : Minima.Endlich X)
  obtain ⟨k,g,e⟩ := duplikatfrei l
  exact ⟨k,g,fun x => (e x).mpr (h x)⟩

def alle (X : Type) [Raum X] : List X := choose (listeEx X)
theorem alleNd (X : Type) [Raum X] : (alle X).Nodup := (choose_spec (listeEx X)).1
theorem inAlle [Raum X] (x : X) : x ∈ alle X := (choose_spec (listeEx X)).2 x

variable [Raum X] [Raum Y]
def liste (p : X → Prop) := (alle X).filter (fun x => decide (p x))
def zahl (p : X → Prop) := (liste p).length
def anzahl (X : Type) [Raum X] := zahl (fun _ : X => True)

theorem mem {p : X → Prop} {x : X} : x ∈ liste p ↔ p x := by
  simp [liste,inAlle]

theorem nd (p : X → Prop) : (liste p).Nodup := (alleNd X).sublist List.filter_sublist

theorem vergleich {p : X → Prop} {l : List X} (h : l.Nodup)
    (e : ∀ x, x ∈ l ↔ p x) : zahl p = l.length :=
  Nat.le_antisymm ((nd p).length_le_of_subset (fun x hx => (e x).mpr (mem.mp hx)))
    (h.length_le_of_subset (fun x hx => mem.mpr ((e x).mp hx)))

theorem alleAnzahl (X : Type) [Raum X] : anzahl X = (alle X).length :=
  vergleich (alleNd X) (fun x => iff_true_intro (inAlle x))

@[simp] theorem finAnzahl (n : Nat) : anzahl (Fin n) = n := by
  rw [anzahl,vergleich (List.nodup_finRange n) (fun x => iff_true_intro (List.mem_finRange x))]
  exact List.length_finRange

theorem mono {p q : X → Prop} (h : ∀ x, p x → q x) : zahl p ≤ zahl q :=
  (nd p).length_le_of_subset (fun x hx => mem.mpr (h x (mem.mp hx)))

theorem streng {p q : X → Prop} (h : ∀ x, p x → q x) {z : X} (hz : q z) (b : ¬p z) :
    zahl p < zahl q := by
  have r : (z::liste p).Nodup := List.nodup_cons.mpr ⟨fun a => b (mem.mp a),nd p⟩
  have t : z::liste p ⊆ liste q := by
    intro x e
    apply mem.mpr
    rcases List.mem_cons.mp e with rfl|g
    · exact hz
    · exact h x (mem.mp g)
  exact r.length_le_of_subset t

theorem voll {p q : X → Prop} (h : ∀ x, p x → q x)
    (z : zahl q ≤ zahl p) {x : X} (e : q x) : p x := by
  exact byContradiction fun b => Nat.not_lt_of_le z (streng h e b)

theorem pos {p : X → Prop} {x : X} (h : p x) : 0 < zahl p := by
  have : [x] ⊆ liste p := by
    intro y e
    obtain rfl := List.mem_singleton.mp e
    exact mem.mpr h
  exact (show [x].Nodup by simp).length_le_of_subset this

theorem leer {p : X → Prop} (e : ∀ x, ¬p x) : zahl p = 0 :=
  vergleich (l:=[]) (by simp) (fun x => by simp [e x])

theorem einzig {p : X → Prop} {x : X} (h : p x) (g : ∀ y, p y → y = x) : zahl p = 1 := by
  apply vergleich (l:=[x]) (by simp)
  intro y
  simp only [List.mem_singleton]
  exact ⟨fun e => e.symm ▸ h,g y⟩

theorem zwei {p : X → Prop} {x y : X} (a : p x) (b : p y) (e : x ≠ y) : 2 ≤ zahl p := by
  have t : [x,y] ⊆ liste p := by
    intro z r
    simp at r
    rcases r with rfl|rfl <;> exact mem.mpr (by assumption)
  exact (show [x,y].Nodup by simp [e]).length_le_of_subset t

theorem verschieden {p : X → Prop} {x : X} (h : p x) (s : 2 ≤ zahl p) :
    ∃ y, p y ∧ y ≠ x := by
  apply byContradiction
  intro b
  have g : ∀ y, p y → y = x := fun y hy => by
    exact byContradiction (fun e => b ⟨y,hy,e⟩)
  have t := einzig h g
  omega

theorem bildLe {p : X → Prop} {q : Y → Prop} (f : X → Y)
    (s : ∀ y, q y → ∃ x, p x ∧ f x = y) : zahl q ≤ zahl p := by
  have r : liste q ⊆ (liste p).map f := by
    intro y e
    obtain ⟨x,h,a⟩ := s y (mem.mp e)
    exact List.mem_map.mpr ⟨x,mem.mpr h,a⟩
  have b := (nd q).length_le_of_subset r
  rw [List.length_map] at b
  exact b

theorem injLe {p : X → Prop} {q : Y → Prop} (f : X → Y)
    (s : ∀ x, p x → q (f x)) (h : ∀ x y, p x → p y → f x = f y → x = y) :
    zahl p ≤ zahl q := by
  have r : ((liste p).map f).Nodup :=
    List.pairwise_map.mpr ((nd p).imp_of_mem
      (fun a b d e => d (h _ _ (mem.mp a) (mem.mp b) e)))
  have t : (liste p).map f ⊆ liste q := by
    intro y e
    obtain ⟨x,a,rfl⟩ := List.mem_map.mp e
    exact mem.mpr (s x (mem.mp a))
  have b := r.length_le_of_subset t
  rw [List.length_map] at b
  exact b

theorem injVoll {p : X → Prop} {q : Y → Prop} (f : X → Y)
    (s : ∀ x, p x → q (f x)) (h : ∀ x y, p x → p y → f x = f y → x = y)
    (z : zahl q ≤ zahl p) (y : Y) (e : q y) : ∃ x, p x ∧ f x = y := by
  let r (v : Y) := ∃ x, p x ∧ f x = v
  have a : ∀ v, r v → q v := by
    rintro v ⟨x,b,rfl⟩
    exact s x b
  have b : zahl p ≤ zahl r := injLe f (fun x b => ⟨x,b,rfl⟩) h
  exact voll a (Nat.le_trans z b) e

theorem surjInj {p : X → Prop} {q : Y → Prop} (f : X → Y)
    (s : ∀ y, q y → ∃ x, p x ∧ f x = y) (z : zahl p ≤ zahl q)
    (x y : X) (a : p x) (b : p y) (e : f x = f y) : x = y := by
  apply byContradiction
  intro d
  let r (v : X) := p v ∧ v ≠ x
  have h : zahl r < zahl p := streng (fun _ t => t.1) a (fun t => t.2 rfl)
  have g : zahl q ≤ zahl r := by
    apply bildLe f
    intro u hu
    obtain ⟨v,hv,rfl⟩ := s u hu
    by_cases w : v = x
    · subst v
      exact ⟨y,⟨b,Ne.symm d⟩,e.symm⟩
    · exact ⟨v,⟨hv,w⟩,rfl⟩
  omega

end
end Lift
