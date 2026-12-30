import VierRegeln

/-!
Konkrete Ausschlusszeugen für dicht, erzeugt mit VierZertifikat.js.
Die Beweise verwenden die gewöhnliche Lean-Kernelprüfung.
Alle endlichen Auswertungen laufen im Kernel.
-/
namespace VierRegeln.TafelDicht
variable {A : Row → Prop}

def choices : List Row :=
  [⟨0,0,0,3⟩,⟨0,0,1,3⟩,⟨0,0,2,0⟩,⟨0,0,2,1⟩,⟨0,0,2,2⟩,⟨0,0,2,3⟩,
   ⟨0,0,3,2⟩,⟨0,0,3,3⟩,⟨0,1,0,0⟩,⟨0,1,0,1⟩,⟨0,1,0,2⟩,⟨0,1,0,3⟩,
   ⟨0,1,1,0⟩,⟨0,1,1,1⟩,⟨0,1,1,2⟩,⟨0,1,1,3⟩,⟨0,1,2,0⟩,⟨0,1,2,1⟩,
   ⟨0,1,2,2⟩,⟨0,1,2,3⟩,⟨0,1,3,0⟩,⟨0,1,3,1⟩,⟨0,1,3,2⟩,⟨0,1,3,3⟩,
   ⟨0,2,0,3⟩,⟨0,2,2,0⟩,⟨0,2,2,1⟩,⟨0,2,2,2⟩,⟨0,2,2,3⟩,⟨0,2,3,1⟩,
   ⟨0,2,3,2⟩,⟨0,2,3,3⟩,⟨1,1,0,3⟩,⟨1,1,1,3⟩,⟨1,1,2,0⟩,⟨1,1,2,1⟩,
   ⟨1,1,2,2⟩,⟨1,1,2,3⟩,⟨1,1,3,2⟩,⟨1,1,3,3⟩,⟨1,2,2,3⟩]

private theorem rows00 (u : Dense A) (k l : I)
    (h : A ⟨0,0,k,l⟩) : (⟨0,0,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact (u.late (.step .start h) 0 rfl (by decide)).elim
  · exact (u.late (.step (.step .start h) h) 0 rfl (by decide)).elim
  · exact (u.late (.step (.step .start h) h) 0 rfl (by decide)).elim
  · decide
  · exact (u.late (.step (.step .start h) h) 0 rfl (by decide)).elim
  · exact (u.late (.step (.step .start h) h) 0 rfl (by decide)).elim
  · exact (u.late (.step (.step (.step .start h) h) h) 0 rfl (by decide)).elim
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact (u.late (.step (.step .start h) h) 0 rfl (by decide)).elim
  · exact (u.late (.step (.step (.step .start h) h) h) 0 rfl (by decide)).elim
  · decide
  · decide

private theorem rows01 (_u : Dense A) (k l : I)
    (h : A ⟨0,1,k,l⟩) : (⟨0,1,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

private theorem rows02 (u : Dense A) (k l : I)
    (h : A ⟨0,2,k,l⟩) : (⟨0,2,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact (u.late (.step (.step .start h) h) 0 rfl (by decide)).elim
  · exact (u.late (.step (.step (.step .start h) h) h) 0 rfl (by decide)).elim
  · exact (u.late (.step (.step .start h) h) 0 rfl (by decide)).elim
  · decide
  · exact ((by decide : ¬ Legal ⟨0,2,1,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨0,2,1,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨0,2,1,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨0,2,1,3⟩) (u.legal h)).elim
  · decide
  · decide
  · decide
  · decide
  · exact (u.late (.step (.step (.step .start h) h) h) 0 rfl (by decide)).elim
  · decide
  · decide
  · decide

private theorem rows03 (u : Dense A) (k l : I)
    (h : A ⟨0,3,k,l⟩) : (⟨0,3,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact ((by decide : ¬ Legal ⟨0,3,0,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨0,3,0,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨0,3,0,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨0,3,0,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨0,3,1,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨0,3,1,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨0,3,1,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨0,3,1,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨0,3,2,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨0,3,2,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨0,3,2,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨0,3,2,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨0,3,3,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨0,3,3,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨0,3,3,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨0,3,3,3⟩) (u.legal h)).elim

private theorem rows10 (u : Dense A) (k l : I)
    (h : A ⟨1,0,k,l⟩) : (⟨1,0,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact ((by decide : ¬ Legal ⟨1,0,0,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,0,0,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,0,0,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,0,0,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,0,1,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,0,1,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,0,1,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,0,1,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,0,2,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,0,2,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,0,2,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,0,2,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,0,3,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,0,3,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,0,3,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,0,3,3⟩) (u.legal h)).elim

private theorem rows11 (u : Dense A) (k l : I)
    (h : A ⟨1,1,k,l⟩) : (⟨1,1,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact (u.late (.step (.step .start h) h) 1 rfl (by decide)).elim
  · exact (u.late (.step (.step .start h) h) 1 rfl (by decide)).elim
  · exact (u.late (.step (.step (.step .start h) h) h) 1 rfl (by decide)).elim
  · decide
  · exact (u.late (.step (.step .start h) h) 1 rfl (by decide)).elim
  · exact (u.late (.step .start h) 1 rfl (by decide)).elim
  · exact (u.late (.step (.step .start h) h) 1 rfl (by decide)).elim
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact (u.late (.step (.step (.step .start h) h) h) 1 rfl (by decide)).elim
  · exact (u.late (.step (.step .start h) h) 1 rfl (by decide)).elim
  · decide
  · decide

private theorem rows12 (u : Dense A) (k l : I)
    (h : A ⟨1,2,k,l⟩) : (⟨1,2,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact ((by decide : ¬ Legal ⟨1,2,0,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,2,0,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,2,0,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,2,0,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,2,1,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,2,1,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,2,1,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,2,1,3⟩) (u.legal h)).elim
  · exact (u.late (.step (.step (.step .start h) h) h) 2 rfl (by decide)).elim
  · exact (u.late (.step (.step .start h) h) 2 rfl (by decide)).elim
  · exact (u.late (.step (.step .start h) h) 2 rfl (by decide)).elim
  · decide
  · exact (u.cyc .start h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start h) h) h 2 (by decide) (by decide)).elim
  · exact (u.late (.step (.step (.step .start h) h) h) 3 rfl (by decide)).elim

private theorem rows13 (u : Dense A) (k l : I)
    (h : A ⟨1,3,k,l⟩) : (⟨1,3,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact ((by decide : ¬ Legal ⟨1,3,0,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,3,0,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,3,0,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,3,0,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,3,1,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,3,1,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,3,1,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,3,1,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,3,2,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,3,2,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,3,2,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,3,2,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,3,3,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,3,3,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,3,3,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨1,3,3,3⟩) (u.legal h)).elim

private theorem rows20 (u : Dense A) (k l : I)
    (h : A ⟨2,0,k,l⟩) : (⟨2,0,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact ((by decide : ¬ Legal ⟨2,0,0,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,0,0,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,0,0,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,0,0,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,0,1,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,0,1,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,0,1,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,0,1,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,0,2,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,0,2,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,0,2,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,0,2,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,0,3,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,0,3,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,0,3,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,0,3,3⟩) (u.legal h)).elim

private theorem rows21 (u : Dense A) (k l : I)
    (h : A ⟨2,1,k,l⟩) : (⟨2,1,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact ((by decide : ¬ Legal ⟨2,1,0,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,1,0,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,1,0,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,1,0,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,1,1,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,1,1,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,1,1,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,1,1,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,1,2,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,1,2,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,1,2,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,1,2,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,1,3,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,1,3,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,1,3,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,1,3,3⟩) (u.legal h)).elim

private theorem rows22 (u : Dense A) (k l : I)
    (h : A ⟨2,2,k,l⟩) : (⟨2,2,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact ((by decide : ¬ Legal ⟨2,2,0,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,2,0,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,2,0,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,2,0,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,2,1,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,2,1,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,2,1,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,2,1,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,2,2,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,2,2,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,2,2,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,2,2,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,2,3,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,2,3,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,2,3,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,2,3,3⟩) (u.legal h)).elim

private theorem rows23 (u : Dense A) (k l : I)
    (h : A ⟨2,3,k,l⟩) : (⟨2,3,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact ((by decide : ¬ Legal ⟨2,3,0,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,3,0,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,3,0,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,3,0,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,3,1,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,3,1,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,3,1,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,3,1,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,3,2,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,3,2,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,3,2,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,3,2,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,3,3,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,3,3,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,3,3,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨2,3,3,3⟩) (u.legal h)).elim

private theorem rows30 (u : Dense A) (k l : I)
    (h : A ⟨3,0,k,l⟩) : (⟨3,0,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact ((by decide : ¬ Legal ⟨3,0,0,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,0,0,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,0,0,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,0,0,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,0,1,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,0,1,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,0,1,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,0,1,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,0,2,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,0,2,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,0,2,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,0,2,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,0,3,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,0,3,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,0,3,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,0,3,3⟩) (u.legal h)).elim

private theorem rows31 (u : Dense A) (k l : I)
    (h : A ⟨3,1,k,l⟩) : (⟨3,1,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact ((by decide : ¬ Legal ⟨3,1,0,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,1,0,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,1,0,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,1,0,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,1,1,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,1,1,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,1,1,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,1,1,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,1,2,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,1,2,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,1,2,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,1,2,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,1,3,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,1,3,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,1,3,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,1,3,3⟩) (u.legal h)).elim

private theorem rows32 (u : Dense A) (k l : I)
    (h : A ⟨3,2,k,l⟩) : (⟨3,2,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact ((by decide : ¬ Legal ⟨3,2,0,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,2,0,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,2,0,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,2,0,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,2,1,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,2,1,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,2,1,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,2,1,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,2,2,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,2,2,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,2,2,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,2,2,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,2,3,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,2,3,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,2,3,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,2,3,3⟩) (u.legal h)).elim

private theorem rows33 (u : Dense A) (k l : I)
    (h : A ⟨3,3,k,l⟩) : (⟨3,3,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact ((by decide : ¬ Legal ⟨3,3,0,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,3,0,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,3,0,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,3,0,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,3,1,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,3,1,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,3,1,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,3,1,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,3,2,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,3,2,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,3,2,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,3,2,3⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,3,3,0⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,3,3,1⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,3,3,2⟩) (u.legal h)).elim
  · exact ((by decide : ¬ Legal ⟨3,3,3,3⟩) (u.legal h)).elim

theorem entries (u : Dense A) : Listed A choices := by
  rintro ⟨i,j,k,l⟩
  revert l k j i
  apply all4 <;> apply all4
  · exact rows00 u
  · exact rows01 u
  · exact rows02 u
  · exact rows03 u
  · exact rows10 u
  · exact rows11 u
  · exact rows12 u
  · exact rows13 u
  · exact rows20 u
  · exact rows21 u
  · exact rows22 u
  · exact rows23 u
  · exact rows30 u
  · exact rows31 u
  · exact rows32 u
  · exact rows33 u

private theorem branch001 (u : Dense A) (b0 : A ⟨1,1,0,3⟩) : False := by
  apply u.cut (entries u) .x8
  exact ⟨
    fun h => u.late (.step (.step .start b0) h) 0 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step (.step .start h) b0) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step (.step (.step .start b0) h) b0) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step .start h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step .start h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step (.step .start h) b0) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step .start h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step .start h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step (.step .start h) b0) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) b0) h) 1 rfl (by decide),
    fun h => u.late (.step (.step (.step .start h) b0) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) b0) h) 1 rfl (by decide),
    fun h => u.late (.step (.step (.step (.step .start b0) h) b0) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step (.step .start h) b0) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step (.step .start h) b0) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) b0) h) 2 rfl (by decide),
    fun h => u.cyc (.step (.step .start b0) b0) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b0) h) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 1 rfl (by decide),
    fun h => u.late (.step (.step (.step .start h) b0) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step (.step (.step .start b0) h) b0) b0) 1 rfl (by decide),
    True.intro⟩

private theorem branch002 (u : Dense A) (b0 : A ⟨1,1,1,3⟩) : False := by
  apply u.cut (entries u) .x8
  exact ⟨
    fun h => u.late (.step (.step .start b0) h) 0 rfl (by decide),
    fun h => u.late (.step (.step .start h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step .start h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step .start h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 1 rfl (by decide),
    fun h => u.late (.step (.step .start h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step .start h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 1 rfl (by decide),
    fun h => u.late (.step (.step .start h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step .start h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 1 rfl (by decide),
    fun h => u.late (.step (.step .start h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 1 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step .start h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step .start h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 2 rfl (by decide),
    fun h => u.cyc (.step .start b0) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step .start h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 1 rfl (by decide),
    fun h => u.late (.step (.step .start h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) b0) 1 rfl (by decide),
    True.intro⟩

private theorem branch003 (u : Dense A) (b0 : A ⟨1,1,2,0⟩) : False := by
  apply u.cut (entries u) .x3
  exact ⟨
    fun h => u.late (.step (.step (.step .start b0) h) h) 0 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) b0) h) 2 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) b0) h) 2 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) b0) h) 2 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) b0) h) 2 rfl (by decide),
    fun h => u.cyc (.step (.step .start b0) b0) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b0) h) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step (.step (.step .start b0) b0) h) h) 3 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) b0) h) 2 rfl (by decide),
    True.intro⟩

private theorem branch004 (u : Dense A) (b0 : A ⟨1,1,2,1⟩) : False := by
  apply u.cut (entries u) .x3
  exact ⟨
    fun h => u.late (.step (.step (.step .start b0) h) h) 0 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 2 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 2 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 2 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 2 rfl (by decide),
    fun h => u.cyc (.step .start b0) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) h) 3 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 2 rfl (by decide),
    True.intro⟩

private theorem branch005 (u : Dense A) (b0 : A ⟨1,1,2,2⟩) : False := by
  apply u.cut (entries u) .x3
  exact ⟨
    fun h => u.late (.step (.step (.step .start b0) h) h) 0 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 2 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 2 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 2 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 2 rfl (by decide),
    fun h => u.cyc (.step .start b0) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) b0) 2 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 2 rfl (by decide),
    True.intro⟩

private theorem branch006 (u : Dense A) (b0 : A ⟨1,1,2,3⟩) (b1 : A ⟨0,2,0,3⟩) : False := by
  apply u.cut (entries u) .x7
  exact ⟨
    fun h => u.cyc (.step (.step (.step (.step .start b1) b1) b0) b1) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step (.step (.step .start h) b0) b1) h) 3 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b1) b1) h) 0 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) h) 1 rfl (by decide),
    fun h => u.cyc (.step (.step (.step (.step .start b1) b1) b0) b1) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step (.step (.step .start b0) h) b1) h) 3 rfl (by decide),
    fun h => u.cyc (.step .start b0) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) h) 3 rfl (by decide),
    fun h => u.cyc (.step (.step (.step (.step .start b1) b1) b0) b1) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step (.step .start h) b1) h) 3 rfl (by decide),
    True.intro⟩

private theorem branch007 (u : Dense A) (b0 : A ⟨1,1,2,3⟩) (b1 : A ⟨0,2,2,3⟩) : False := by
  apply u.cut (entries u) .x7
  exact ⟨
    fun h => u.cyc (.step (.step .start b0) b1) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step (.step .start b0) b1) h) 3 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b1) h) h) 0 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) h) 1 rfl (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step (.step .start b0) b1) h) 3 rfl (by decide),
    fun h => u.cyc (.step .start b0) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step (.step .start b0) b1) h) 3 rfl (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step (.step .start b0) b1) h) 3 rfl (by decide),
    True.intro⟩

private theorem branch008 (u : Dense A) (b0 : A ⟨1,1,2,3⟩) (b1 : A ⟨1,2,2,3⟩) : False := by
  apply u.cut (entries u) .x7
  exact ⟨
    fun h => u.cyc (.step (.step .start b0) b1) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step (.step .start b0) b1) h) 3 rfl (by decide),
    fun h => u.late (.step (.step (.step .start h) h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) h) 1 rfl (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step (.step .start b0) b1) h) 3 rfl (by decide),
    fun h => u.cyc (.step .start b0) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step (.step .start b0) b1) h) 3 rfl (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step (.step .start b0) b1) h) 3 rfl (by decide),
    True.intro⟩

private theorem branch009 (u : Dense A) (b0 : A ⟨1,1,2,3⟩) : False := by
  apply u.cut (entries u) .x3
  exact ⟨
    fun h => branch006 u b0 h,
    fun h => u.late (.step (.step (.step .start h) b0) h) 2 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) h) 2 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 2 rfl (by decide),
    fun h => branch007 u b0 h,
    fun h => u.cyc (.step .start b0) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) h) 3 rfl (by decide),
    fun h => branch008 u b0 h,
    True.intro⟩

private theorem branch010 (u : Dense A) (b0 : A ⟨1,1,3,2⟩) : False := by
  apply u.cut (entries u) .x3
  exact ⟨
    fun h => u.cyc (.step (.step (.step (.step (.step .start h) h) b0) b0) h) b0 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step (.step .start h) b0) b0) h) b0 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) h) b0 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b0 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b0 2 (by decide) (by decide),
    fun h => u.cyc (.step .start b0) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b0 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b0 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b0 2 (by decide) (by decide),
    True.intro⟩

private theorem branch011 (u : Dense A) (b0 : A ⟨1,1,3,3⟩) (b1 : A ⟨0,2,2,0⟩) : False := by
  apply u.cut (entries u) .p18
  exact ⟨
    fun h => u.late (.step (.step .start b1) h) 0 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) b1) 0 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 0 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) b1) 0 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b1) h) b1) 0 rfl (by decide),
    fun h => u.late (.step (.step .start h) b1) 0 rfl (by decide),
    fun h => u.late (.step (.step .start b1) h) 0 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 1 rfl (by decide),
    fun h => u.late (.step (.step .start b1) h) 0 rfl (by decide),
    fun h => u.late (.step (.step .start b1) h) 0 rfl (by decide),
    fun h => u.late (.step (.step .start h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 1 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) b1) 2 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b1) h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 1 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) b1) 2 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 1 rfl (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b1) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step (.step .start b1) h) b1) 0 rfl (by decide),
    fun h => u.late (.step (.step .start b1) h) 0 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) b1) 2 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 2 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) b0) 3 rfl (by decide),
    fun h => u.cyc (.step .start b0) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) b0) 3 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b1) h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step .start b1) h) 1 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) b0) 1 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 1 rfl (by decide),
    fun h => u.late (.step (.step .start h) b1) 2 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b1) h) b1) 2 rfl (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b1) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) b0) 3 rfl (by decide),
    True.intro⟩

private theorem branch012 (u : Dense A) (b0 : A ⟨1,1,3,3⟩) : False := by
  apply u.cut (entries u) .x3
  exact ⟨
    fun h => u.late (.step (.step (.step .start b0) h) b0) 3 rfl (by decide),
    fun h => branch011 u b0 h,
    fun h => u.late (.step (.step (.step .start b0) h) h) 2 rfl (by decide),
    fun h => u.late (.step (.step .start b0) h) 2 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) b0) 3 rfl (by decide),
    fun h => u.cyc (.step .start b0) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) b0) 3 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) b0) 3 rfl (by decide),
    True.intro⟩

private theorem branch013 (u : Dense A) (b0 : A ⟨1,2,2,3⟩) : False := by
  apply u.cut (entries u) .x7
  exact ⟨
    fun h => u.cyc (.step (.step .start b0) b0) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step (.step .start b0) b0) h) 3 rfl (by decide),
    fun h => u.late (.step (.step (.step (.step .start b0) b0) h) h) 0 rfl (by decide),
    fun h => u.late (.step (.step (.step .start b0) h) h) 1 rfl (by decide),
    fun h => u.cyc (.step (.step .start b0) b0) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step (.step .start b0) b0) h) 3 rfl (by decide),
    fun h => u.cyc (.step .start b0) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b0) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step (.step .start b0) b0) h) 3 rfl (by decide),
    fun h => u.cyc (.step (.step .start b0) b0) h 2 (by decide) (by decide),
    fun h => u.late (.step (.step (.step .start b0) b0) h) 3 rfl (by decide),
    True.intro⟩

theorem impossible (u : Dense A) : False := by
  apply u.cut (entries u) .x1
  exact ⟨
    fun h => branch001 u h,
    fun h => branch002 u h,
    fun h => branch003 u h,
    fun h => branch004 u h,
    fun h => branch005 u h,
    fun h => branch009 u h,
    fun h => branch010 u h,
    fun h => branch012 u h,
    fun h => branch013 u h,
    True.intro⟩

end VierRegeln.TafelDicht
