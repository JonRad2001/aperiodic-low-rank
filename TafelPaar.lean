import VierRegeln

/-!
Konkrete Ausschlusszeugen für 0101, erzeugt mit VierZertifikat.js.
Die Beweise verwenden die gewöhnliche Lean-Kernelprüfung.
Alle endlichen Auswertungen laufen im Kernel.
-/
namespace VierRegeln.TafelPaar
variable {A : Row → Prop}

def choices : List Row :=
  [⟨0,1,0,0⟩,⟨0,1,0,1⟩,⟨0,1,0,2⟩,⟨0,1,0,3⟩,⟨0,1,1,0⟩,⟨0,1,1,1⟩,
   ⟨0,1,1,2⟩,⟨0,1,1,3⟩,⟨0,1,2,0⟩,⟨0,1,2,1⟩,⟨0,1,2,2⟩,⟨0,1,2,3⟩,
   ⟨0,1,3,0⟩,⟨0,1,3,1⟩,⟨0,1,3,2⟩,⟨0,1,3,3⟩,⟨0,3,0,1⟩,⟨0,3,0,3⟩,
   ⟨0,3,1,1⟩,⟨0,3,1,2⟩,⟨0,3,1,3⟩,⟨0,3,2,1⟩,⟨0,3,2,3⟩,⟨0,3,3,1⟩,
   ⟨0,3,3,2⟩,⟨0,3,3,3⟩,⟨2,1,0,0⟩,⟨2,1,0,1⟩,⟨2,1,0,2⟩,⟨2,1,0,3⟩,
   ⟨2,1,2,0⟩,⟨2,1,2,1⟩,⟨2,1,2,2⟩,⟨2,1,2,3⟩,⟨2,1,3,0⟩,⟨2,1,3,2⟩,
   ⟨2,3,0,1⟩,⟨2,3,0,3⟩,⟨2,3,2,1⟩,⟨2,3,2,3⟩,⟨3,2,1,0⟩,⟨3,2,2,3⟩]

private theorem rows00 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (k l : I)
    (h : A ⟨0,0,k,l⟩) : (⟨0,0,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact (u.one (.step .start h) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 0 rfl (by decide)).elim

private theorem rows01 (_u : Rules A 4) (_b0 : A ⟨0,1,0,1⟩) (k l : I)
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

private theorem rows02 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (k l : I)
    (h : A ⟨0,2,k,l⟩) : (⟨0,2,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim

private theorem rows03 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (k l : I)
    (h : A ⟨0,3,k,l⟩) : (⟨0,3,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact (u.one (.step (.step .start h) h) 0 rfl (by decide)).elim
  · decide
  · exact (u.one (.step (.step (.step .start h) h) b0) 0 rfl (by decide)).elim
  · decide
  · exact (u.one (.step (.step (.step .start b0) h) h) 0 rfl (by decide)).elim
  · decide
  · decide
  · decide
  · exact (u.one (.step (.step (.step .start b0) h) h) 0 rfl (by decide)).elim
  · decide
  · exact (u.one (.step (.step (.step .start h) h) b0) 0 rfl (by decide)).elim
  · decide
  · exact (u.one (.step (.step .start h) h) 0 rfl (by decide)).elim
  · decide
  · decide
  · decide

private theorem rows10 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (k l : I)
    (h : A ⟨1,0,k,l⟩) : (⟨1,0,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim

private theorem rows11 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (k l : I)
    (h : A ⟨1,1,k,l⟩) : (⟨1,1,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact (u.one (.step (.step .start b0) h) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 1 rfl (by decide)).elim
  · exact (u.one (.step .start h) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 1 rfl (by decide)).elim

private theorem rows12 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (k l : I)
    (h : A ⟨1,2,k,l⟩) : (⟨1,2,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start b0) h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start b0) h) h 1 (by decide) (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) h) 2 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) h) 2 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) h) 2 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) h) 2 rfl (by decide)).elim
  · exact (u.cyc .start h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start h) h) h 2 (by decide) (by decide)).elim
  · exact (u.one (.step (.step (.step .start h) h) h) 3 rfl (by decide)).elim

private theorem rows13 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (k l : I)
    (h : A ⟨1,3,k,l⟩) : (⟨1,3,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start b0) h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc .start h 0 (by decide) (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 1 rfl (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 1 (by decide) (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 1 rfl (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start b0) h) h 1 (by decide) (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 1 rfl (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start h) h) h 2 (by decide) (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 1 rfl (by decide)).elim

private theorem rows20 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (k l : I)
    (h : A ⟨2,0,k,l⟩) : (⟨2,0,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact (u.cyc (.step .start h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start b0) h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start b0) h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.cyc (.step .start h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc .start h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start h) h) h 2 (by decide) (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim

private theorem rows21 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (k l : I)
    (h : A ⟨2,1,k,l⟩) : (⟨2,1,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · decide
  · decide
  · decide
  · decide
  · exact (u.one (.step (.step (.step .start b0) h) h) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) h) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) h) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) h) 1 rfl (by decide)).elim
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact (u.one (.step (.step (.step .start h) h) b0) 1 rfl (by decide)).elim
  · decide
  · exact (u.one (.step (.step (.step .start h) h) b0) 1 rfl (by decide)).elim

private theorem rows22 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (k l : I)
    (h : A ⟨2,2,k,l⟩) : (⟨2,2,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact (u.cyc (.step .start h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start b0) h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start b0) h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start b0) h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start b0) h) h 1 (by decide) (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 2 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 2 rfl (by decide)).elim
  · exact (u.one (.step .start h) 2 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 2 rfl (by decide)).elim
  · exact (u.cyc (.step .start h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 2 (by decide) (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 2 rfl (by decide)).elim

private theorem rows23 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (k l : I)
    (h : A ⟨2,3,k,l⟩) : (⟨2,3,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact (u.cyc (.step (.step .start h) h) h 0 (by decide) (by decide)).elim
  · decide
  · exact (u.cyc (.step (.step .start h) h) h 0 (by decide) (by decide)).elim
  · decide
  · exact (u.cyc .start h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start h) h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 1 (by decide) (by decide)).elim
  · exact (u.one (.step (.step (.step .start h) h) b0) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start h) h) b0) 0 rfl (by decide)).elim
  · decide
  · exact (u.one (.step (.step .start h) h) 2 rfl (by decide)).elim
  · decide
  · exact (u.cyc (.step .start h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start h) h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 2 (by decide) (by decide)).elim
  · exact (u.one (.step (.step .start h) h) 3 rfl (by decide)).elim

private theorem rows30 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (k l : I)
    (h : A ⟨3,0,k,l⟩) : (⟨3,0,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact (u.cyc (.step .start h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 0 (by decide) (by decide)).elim
  · exact (u.one (.step (.step .start h) h) 3 rfl (by decide)).elim
  · exact (u.cyc (.step (.step .start b0) h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc .start h 0 (by decide) (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) h) 3 rfl (by decide)).elim
  · exact (u.cyc (.step (.step .start b0) h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.one (.step (.step (.step .start h) h) h) 2 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) h) 3 rfl (by decide)).elim
  · exact (u.cyc (.step .start h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start h) h) h 2 (by decide) (by decide)).elim
  · exact (u.one (.step (.step .start h) h) 3 rfl (by decide)).elim

private theorem rows31 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (k l : I)
    (h : A ⟨3,1,k,l⟩) : (⟨3,1,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact (u.one (.step (.step (.step .start b0) h) b0) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 1 rfl (by decide)).elim

private theorem rows32 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (k l : I)
    (h : A ⟨3,2,k,l⟩) : (⟨3,2,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact (u.cyc (.step (.step .start h) h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc .start h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 0 (by decide) (by decide)).elim
  · exact (u.one (.step (.step (.step .start h) h) h) 3 rfl (by decide)).elim
  · decide
  · exact (u.cyc (.step (.step .start h) h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start h) h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step (.step (.step .start b0) h) h) b0) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step (.step (.step .start b0) h) h) b0) h 0 (by decide) (by decide)).elim
  · exact (u.one (.step (.step (.step .start h) h) h) 2 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) h) 2 rfl (by decide)).elim
  · decide
  · exact (u.cyc (.step (.step .start h) h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 2 (by decide) (by decide)).elim
  · exact (u.one (.step (.step .start h) h) 3 rfl (by decide)).elim

private theorem rows33 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (k l : I)
    (h : A ⟨3,3,k,l⟩) : (⟨3,3,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact (u.cyc (.step .start h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start b0) h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 0 (by decide) (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 3 rfl (by decide)).elim
  · exact (u.cyc (.step (.step .start b0) h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 1 (by decide) (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 3 rfl (by decide)).elim
  · exact (u.cyc (.step (.step .start b0) h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start b0) h) h 1 (by decide) (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 3 rfl (by decide)).elim
  · exact (u.one (.step (.step .start b0) h) 3 rfl (by decide)).elim
  · exact (u.cyc (.step .start h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 2 (by decide) (by decide)).elim
  · exact (u.one (.step .start h) 3 rfl (by decide)).elim

theorem entries (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) : Listed A choices := by
  rintro ⟨i,j,k,l⟩
  revert l k j i
  apply all4 <;> apply all4
  · exact rows00 u b0
  · exact rows01 u b0
  · exact rows02 u b0
  · exact rows03 u b0
  · exact rows10 u b0
  · exact rows11 u b0
  · exact rows12 u b0
  · exact rows13 u b0
  · exact rows20 u b0
  · exact rows21 u b0
  · exact rows22 u b0
  · exact rows23 u b0
  · exact rows30 u b0
  · exact rows31 u b0
  · exact rows32 u b0
  · exact rows33 u b0

private theorem branch001 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,0,0⟩) : False := by
  apply u.cut (entries u b0) .x2
  exact ⟨
    fun h => u.cyc (.step (.step (.step .start b0) h) b1) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b1) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b1) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b1) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b1) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b1) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b1) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b1) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b1) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b1) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b1) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b1) b1 0 (by decide) (by decide),
    True.intro⟩

private theorem branch002 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,0,1⟩) (b2 : A ⟨0,1,3,0⟩) : False := by
  apply u.cut (entries u b0) .x2
  exact ⟨
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) h 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start h) b2) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start h) b2) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    True.intro⟩

private theorem branch003 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,0,1⟩) (b2 : A ⟨0,1,3,1⟩) : False := by
  apply u.cut (entries u b0) .x2
  exact ⟨
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.two (.step (.step (.step (.step .start b0) b1) b2) h) (.step (.step (.step (.step .start b0) b1) b2) b0) 3 1 rfl rfl (by decide) (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.two (.step (.step (.step (.step .start b0) b1) b2) h) (.step (.step (.step (.step .start b0) b1) b2) b0) 3 1 rfl rfl (by decide) (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.two (.step (.step (.step (.step .start b0) b1) b2) h) (.step (.step (.step (.step .start b0) b1) b2) b0) 3 1 rfl rfl (by decide) (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) h 2 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) b1) h) 3 rfl (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.two (.step (.step (.step (.step .start b0) b1) b2) h) (.step (.step (.step (.step .start b0) b1) b2) b0) 3 1 rfl rfl (by decide) (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b2) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start h) b2) b0) 1 rfl (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    True.intro⟩

private theorem branch004 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,0,1⟩) (b2 : A ⟨0,1,3,2⟩) : False := by
  apply u.cut (entries u b0) .x2
  exact ⟨
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 2 (by decide) (by decide),
    True.intro⟩

private theorem branch005 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,0,1⟩) (b2 : A ⟨0,1,3,3⟩) : False := by
  apply u.cut (entries u b0) .x2
  exact ⟨
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.two (.step (.step (.step (.step .start b0) b1) b2) h) (.step (.step (.step (.step .start b0) b1) b2) b0) 3 1 rfl rfl (by decide) (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.two (.step (.step (.step (.step .start b0) b1) b2) h) (.step (.step (.step (.step .start b0) b1) b2) b0) 3 1 rfl rfl (by decide) (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.two (.step (.step (.step (.step .start b0) b1) b2) h) (.step (.step (.step (.step .start b0) b1) b2) b0) 3 1 rfl rfl (by decide) (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) h 2 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) b1) h) 3 rfl (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) h) b2) 3 rfl (by decide),
    fun h => u.cyc (.step (.step .start h) b2) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step .start h) b2) 3 rfl (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step .start h) b2) 3 rfl (by decide),
    True.intro⟩

private theorem branch006 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,0,1⟩) (b2 : A ⟨2,1,3,0⟩) : False := by
  apply u.cut (entries u b0) .x2
  exact ⟨
    fun h => u.cyc (.step (.step .start b0) h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 0 (by decide) (by decide),
    True.intro⟩

private theorem branch007 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,0,1⟩) (b2 : A ⟨2,1,3,2⟩) : False := by
  apply u.cut (entries u b0) .x2
  exact ⟨
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b2) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b2) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b2) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b2) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b2) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 2 (by decide) (by decide),
    True.intro⟩

private theorem branch008 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,0,1⟩) : False := by
  apply u.cut (entries u b0) .x5
  exact ⟨
    fun h => u.one (.step (.step (.step .start b0) b1) h) 1 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b0) b1) h) 1 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b0) b1) h) 1 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b0) b1) h) 1 rfl (by decide),
    fun h => branch002 u b0 b1 h,
    fun h => branch003 u b0 b1 h,
    fun h => branch004 u b0 b1 h,
    fun h => branch005 u b0 b1 h,
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.two (.step (.step (.step (.step .start b0) b1) h) h) (.step (.step (.step (.step .start b0) b1) h) b0) 3 1 rfl rfl (by decide) (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) h 2 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) b1) h) 3 rfl (by decide),
    fun h => branch006 u b0 b1 h,
    fun h => branch007 u b0 b1 h,
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    True.intro⟩

private theorem branch009 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,0,2⟩) : False := by
  apply u.cut (entries u b0) .x2
  exact ⟨
    fun h => u.cyc (.step (.step (.step .start b0) h) b1) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b1) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b1) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b1) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b1) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b1) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b1) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b1) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b1) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b1) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b1) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b1) b1 0 (by decide) (by decide),
    True.intro⟩

private theorem branch010 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,0,3⟩) (b2 : A ⟨0,1,3,0⟩) : False := by
  apply u.cut (entries u b0) .x2
  exact ⟨
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) h 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start h) b2) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start h) b1) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    True.intro⟩

private theorem branch011 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,0,3⟩) (b2 : A ⟨0,1,3,1⟩) : False := by
  apply u.cut (entries u b0) .x2
  exact ⟨
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.two (.step (.step (.step (.step .start b0) b1) b2) h) (.step (.step (.step (.step .start b0) b1) b2) b0) 3 1 rfl rfl (by decide) (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.two (.step (.step (.step (.step .start b0) b1) b2) h) (.step (.step (.step (.step .start b0) b1) b2) b0) 3 1 rfl rfl (by decide) (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.two (.step (.step (.step (.step .start b0) b1) b2) h) (.step (.step (.step (.step .start b0) b1) b2) b0) 3 1 rfl rfl (by decide) (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) h 2 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) b1) h) 3 rfl (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.two (.step (.step (.step (.step .start b0) b1) b2) h) (.step (.step (.step (.step .start b0) b1) b2) b0) 3 1 rfl rfl (by decide) (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b2) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start h) b2) b0) 1 rfl (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    True.intro⟩

private theorem branch012 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,0,3⟩) (b2 : A ⟨0,1,3,2⟩) : False := by
  apply u.cut (entries u b0) .x2
  exact ⟨
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b1) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b1) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b1) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 2 (by decide) (by decide),
    True.intro⟩

private theorem branch013 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,0,3⟩) (b2 : A ⟨0,1,3,3⟩) : False := by
  apply u.cut (entries u b0) .x2
  exact ⟨
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start h) b1) b2) 3 rfl (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.two (.step (.step (.step (.step .start b0) b1) b2) h) (.step (.step (.step (.step .start b0) b1) b2) b0) 3 1 rfl rfl (by decide) (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.two (.step (.step (.step (.step .start b0) b1) b2) h) (.step (.step (.step (.step .start b0) b1) b2) b0) 3 1 rfl rfl (by decide) (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) h 2 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) b1) h) 3 rfl (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) h) b2) 3 rfl (by decide),
    fun h => u.cyc (.step (.step .start h) b2) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step .start h) b2) 3 rfl (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step .start h) b2) 3 rfl (by decide),
    True.intro⟩

private theorem branch014 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,0,3⟩) (b2 : A ⟨2,1,3,0⟩) : False := by
  apply u.cut (entries u b0) .x2
  exact ⟨
    fun h => u.cyc (.step (.step .start b0) h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 0 (by decide) (by decide),
    True.intro⟩

private theorem branch015 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,0,3⟩) (b2 : A ⟨2,1,3,2⟩) : False := by
  apply u.cut (entries u b0) .x2
  exact ⟨
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b1) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b2) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b1) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b2) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b2) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b2) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b2) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 2 (by decide) (by decide),
    True.intro⟩

private theorem branch016 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,0,3⟩) : False := by
  apply u.cut (entries u b0) .x5
  exact ⟨
    fun h => u.one (.step (.step (.step .start b0) b1) h) 1 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b0) b1) h) 1 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b0) b1) h) 1 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b0) b1) h) 1 rfl (by decide),
    fun h => branch010 u b0 b1 h,
    fun h => branch011 u b0 b1 h,
    fun h => branch012 u b0 b1 h,
    fun h => branch013 u b0 b1 h,
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.two (.step (.step (.step (.step .start b0) b1) h) h) (.step (.step (.step (.step .start b0) b1) h) b0) 3 1 rfl rfl (by decide) (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) h 2 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) b1) h) 3 rfl (by decide),
    fun h => branch014 u b0 b1 h,
    fun h => branch015 u b0 b1 h,
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    True.intro⟩

private theorem branch017 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,2,0⟩) : False := by
  apply u.cut (entries u b0) .x2
  exact ⟨
    fun h => u.two (.step (.step (.step (.step .start b0) h) b1) b1) (.step (.step (.step (.step .start b0) h) b1) b0) 2 0 rfl rfl (by decide) (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start h) b1) b0) 0 rfl (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.two (.step (.step (.step (.step .start b0) b1) h) h) (.step (.step (.step (.step .start b0) b1) h) b0) 3 1 rfl rfl (by decide) (by decide) (by decide),
    fun h => u.two (.step (.step (.step (.step .start b0) h) b1) b1) (.step (.step (.step (.step .start b0) h) b1) b0) 2 0 rfl rfl (by decide) (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start h) b1) b0) 0 rfl (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) h 2 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) b1) h) 3 rfl (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b1) h 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b1) h 0 (by decide) (by decide),
    fun h => u.two (.step (.step (.step (.step .start b0) h) b1) b1) (.step (.step (.step (.step .start b0) h) b1) b0) 2 0 rfl rfl (by decide) (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start h) b1) b0) 0 rfl (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) b1) h) 2 rfl (by decide),
    True.intro⟩

private theorem branch018 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,2,1⟩) : False := by
  apply u.cut (entries u b0) .x5
  exact ⟨
    fun h => u.one (.step (.step .start b1) h) 1 rfl (by decide),
    fun h => u.one (.step (.step .start b1) h) 1 rfl (by decide),
    fun h => u.one (.step (.step .start b1) h) 1 rfl (by decide),
    fun h => u.one (.step (.step .start b1) h) 1 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 1 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 1 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 1 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 1 rfl (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start b1) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 1 rfl (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 2 (by decide) (by decide),
    fun h => u.one (.step (.step .start b1) h) 3 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 1 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 1 rfl (by decide),
    fun h => u.cyc (.step .start b1) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step .start b1) h) 2 rfl (by decide),
    True.intro⟩

private theorem branch019 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,2,2⟩) : False := by
  apply u.cut (entries u b0) .x2
  exact ⟨
    fun h => u.one (.step (.step (.step .start b0) h) b1) 2 rfl (by decide),
    fun h => u.one (.step (.step .start h) b1) 2 rfl (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start b1) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) h) b1) 2 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b0) h) b1) 2 rfl (by decide),
    fun h => u.one (.step (.step .start h) b1) 2 rfl (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 2 (by decide) (by decide),
    fun h => u.one (.step (.step .start b1) h) 3 rfl (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b1) h 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b1) h 0 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) h) b1) 2 rfl (by decide),
    fun h => u.one (.step (.step .start h) b1) 2 rfl (by decide),
    fun h => u.cyc (.step .start b1) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step .start b1) h) 2 rfl (by decide),
    True.intro⟩

private theorem branch020 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,2,3⟩) (b2 : A ⟨0,1,3,0⟩) : False := by
  apply u.cut (entries u b0) .x2
  exact ⟨
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step .start h) b2) 0 rfl (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start b1) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) h) b2) 0 rfl (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) h) b2) 0 rfl (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 2 (by decide) (by decide),
    fun h => u.one (.step (.step .start b1) h) 3 rfl (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b1) h) b2) h 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start h) b2) b2) 0 rfl (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) b1) h) 2 rfl (by decide),
    True.intro⟩

private theorem branch021 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,2,3⟩) (b2 : A ⟨0,1,3,2⟩) : False := by
  apply u.cut (entries u b0) .x2
  exact ⟨
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b1) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b1) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 2 (by decide) (by decide),
    True.intro⟩

private theorem branch022 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,2,3⟩) (b2 : A ⟨2,1,3,0⟩) : False := by
  apply u.cut (entries u b0) .x2
  exact ⟨
    fun h => u.cyc (.step (.step .start b0) h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step .start b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 0 (by decide) (by decide),
    True.intro⟩

private theorem branch023 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,2,3⟩) (b2 : A ⟨2,1,3,2⟩) : False := by
  apply u.cut (entries u b0) .x2
  exact ⟨
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b1) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b1) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b2 2 (by decide) (by decide),
    True.intro⟩

private theorem branch024 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,2,3⟩) : False := by
  apply u.cut (entries u b0) .x5
  exact ⟨
    fun h => u.one (.step (.step (.step .start b0) b1) h) 1 rfl (by decide),
    fun h => u.one (.step (.step .start b1) h) 1 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b0) b1) h) 1 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b0) b1) h) 1 rfl (by decide),
    fun h => branch020 u b0 b1 h,
    fun h => u.one (.step (.step (.step .start b1) h) b0) 1 rfl (by decide),
    fun h => branch021 u b0 b1 h,
    fun h => u.one (.step (.step (.step .start b1) h) b0) 1 rfl (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start b1) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 1 rfl (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 2 (by decide) (by decide),
    fun h => u.one (.step (.step .start b1) h) 3 rfl (by decide),
    fun h => branch022 u b0 b1 h,
    fun h => branch023 u b0 b1 h,
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) b1) h) 2 rfl (by decide),
    True.intro⟩

private theorem branch025 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,3,0⟩) : False := by
  apply u.cut (entries u b0) .x2
  exact ⟨
    fun h => u.cyc (.step (.step .start b0) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b1 0 (by decide) (by decide),
    True.intro⟩

private theorem branch026 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,1,3,2⟩) : False := by
  apply u.cut (entries u b0) .x2
  exact ⟨
    fun h => u.cyc (.step (.step (.step .start b0) b1) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b1) b1 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b1) b1 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) b1 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) b1 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) b1 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b1 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b1 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b1 2 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b1 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b1 2 (by decide) (by decide),
    True.intro⟩

private theorem branch027 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,3,0,1⟩) (b2 : A ⟨0,1,1,0⟩) : False := by
  apply u.cut (entries u b0) .p33
  exact ⟨
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step (.step .start b0) b1) h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step (.step .start b0) b1) h) b2) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step (.step .start b0) b1) h) b2) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step (.step .start b0) b1) h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b2) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b2) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b2) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b2) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b2) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step (.step .start b0) b1) h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step (.step .start b0) b1) h) b2) b1 1 (by decide) (by decide),
    True.intro⟩

private theorem branch028 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,3,0,1⟩) (b2 : A ⟨3,2,2,3⟩) : False := by
  apply u.cut (entries u b0) .p33
  exact ⟨
    fun h => u.cyc (.step (.step .start b2) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b2) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b2) h) b2) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b2) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b2) h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b2) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b2) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b2) h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b2) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b2) h) b2) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b2) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b2) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b2) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b2) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b2) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step .start b2) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b2) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b2) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b2) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b2) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step .start b2) h 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b2) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b2) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b2) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b2) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b2) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b2) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step .start b2) h 0 (by decide) (by decide),
    fun h => u.cyc (.step .start b2) h 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b2) h) b2) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b2) h) b2) b1 0 (by decide) (by decide),
    True.intro⟩

private theorem branch029 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,3,0,1⟩) : False := by
  apply u.cut (entries u b0) .p45
  exact ⟨
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    fun h => branch027 u b0 b1 h,
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step (.step .start b0) b1) h) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step (.step .start b0) b1) h) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 2 (by decide) (by decide),
    fun h => branch028 u b0 b1 h,
    True.intro⟩

private theorem branch030 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,3,0,3⟩) : False := by
  apply u.cut (entries u b0) .x5
  exact ⟨
    fun h => u.cyc (.step (.step (.step (.step .start b0) b1) b1) h) b1 0 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) b1) h) 1 rfl (by decide),
    fun h => u.cyc (.step (.step (.step (.step .start b0) b1) b1) h) b1 0 (by decide) (by decide),
    fun h => u.two (.step (.step (.step (.step .start b0) b1) h) b1) (.step (.step (.step (.step .start b0) b1) h) b0) 3 1 rfl rfl (by decide) (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b1) h) h) b1 0 (by decide) (by decide),
    fun h => u.two (.step (.step (.step (.step .start b0) b1) h) b1) (.step (.step (.step (.step .start b0) b1) h) b0) 3 1 rfl rfl (by decide) (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 2 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) b1) h) 3 rfl (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.two (.step (.step (.step (.step .start b0) b1) h) b1) (.step (.step (.step (.step .start b0) b1) h) b0) 3 1 rfl rfl (by decide) (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 2 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) b1) h) 3 rfl (by decide),
    fun h => u.cyc (.step .start b1) h 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b1) h 0 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start h) b1) h) 3 rfl (by decide),
    True.intro⟩

private theorem branch031 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,3,2,1⟩) : False := by
  apply u.cut (entries u b0) .x5
  exact ⟨
    fun h => u.cyc (.step (.step (.step (.step .start b0) b1) b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b1) h) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step (.step .start b0) b1) b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step .start b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) b1) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start h) b1) h) 2 rfl (by decide),
    True.intro⟩

private theorem branch032 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,3,2,3⟩) (b2 : A ⟨0,1,1,0⟩) : False := by
  apply u.cut (entries u b0) .p33
  exact ⟨
    fun h => u.one (.step (.step .start b1) h) 0 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 0 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b2) 0 rfl (by decide),
    fun h => u.one (.step (.step .start b1) h) 1 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b2) 1 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 1 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 0 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b2) 1 rfl (by decide),
    fun h => u.one (.step (.step .start b1) h) 2 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b2) 0 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 1 rfl (by decide),
    fun h => u.one (.step (.step .start b1) h) 3 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b0) h) b2) 0 rfl (by decide),
    fun h => u.one (.step (.step .start h) b2) 0 rfl (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start b1) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) h) b2) 0 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b0) h) b2) 0 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b0) h) b2) 0 rfl (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start b1) h 2 (by decide) (by decide),
    fun h => u.one (.step (.step .start b1) h) 3 rfl (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 0 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) h) b2) 1 rfl (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 0 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) h) b2) 1 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b0) h) b2) 1 rfl (by decide),
    fun h => u.one (.step (.step .start h) b2) 1 rfl (by decide),
    fun h => u.one (.step (.step .start b1) h) 2 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b0) h) b2) 1 rfl (by decide),
    fun h => u.cyc (.step .start b1) h 0 (by decide) (by decide),
    fun h => u.cyc (.step .start b1) h 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b1) h) b2) h 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b1) h) b2) h 1 (by decide) (by decide),
    True.intro⟩

private theorem branch033 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,3,2,3⟩) (b2 : A ⟨3,2,2,3⟩) : False := by
  apply u.cut (entries u b0) .p33
  exact ⟨
    fun h => u.one (.step (.step .start b1) h) 0 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 0 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b2) 3 rfl (by decide),
    fun h => u.one (.step (.step .start b1) h) 1 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b2) 2 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 1 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 0 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b2) 2 rfl (by decide),
    fun h => u.one (.step (.step .start b1) h) 2 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b2) 3 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 1 rfl (by decide),
    fun h => u.one (.step (.step .start b1) h) 3 rfl (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b2) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step .start h) b2) 3 rfl (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start b1) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) h) b2) 3 rfl (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b2) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) h) b2) 3 rfl (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start b1) h 2 (by decide) (by decide),
    fun h => u.one (.step (.step .start b1) h) 3 rfl (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b2) h 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b2) h 0 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) h) b2) 2 rfl (by decide),
    fun h => u.one (.step (.step .start h) b2) 2 rfl (by decide),
    fun h => u.one (.step (.step .start b1) h) 2 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b0) h) b2) 2 rfl (by decide),
    fun h => u.cyc (.step .start b1) h 0 (by decide) (by decide),
    fun h => u.cyc (.step .start b1) h 2 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b2) 3 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b2) 2 rfl (by decide),
    True.intro⟩

private theorem branch034 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨2,3,2,3⟩) : False := by
  apply u.cut (entries u b0) .p45
  exact ⟨
    fun h => u.one (.step (.step .start b1) h) 0 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 0 rfl (by decide),
    fun h => branch032 u b0 b1 h,
    fun h => u.one (.step (.step .start b1) h) 1 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) h) 1 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 1 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 0 rfl (by decide),
    fun h => u.one (.step (.step .start b1) h) 2 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) h) 0 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 1 rfl (by decide),
    fun h => u.cyc (.step .start b1) h 2 (by decide) (by decide),
    fun h => u.one (.step (.step .start b1) h) 3 rfl (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start b1) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 1 rfl (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start b1) h 2 (by decide) (by decide),
    fun h => u.one (.step (.step .start b1) h) 3 rfl (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 0 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 0 rfl (by decide),
    fun h => u.one (.step (.step .start b1) h) 2 rfl (by decide),
    fun h => u.cyc (.step .start b1) h 0 (by decide) (by decide),
    fun h => u.cyc (.step .start b1) h 2 (by decide) (by decide),
    fun h => branch033 u b0 b1 h,
    True.intro⟩

private theorem branch035 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨3,2,1,0⟩) : False := by
  apply u.cut (entries u b0) .p33
  exact ⟨
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step (.step .start b0) b1) h) b0) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step (.step .start b0) b1) h) b0) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step (.step .start b0) b1) h) b0) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step (.step .start b0) b1) h) b0) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 2 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step .start h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) h) b1 1 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b0) b1) h 2 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) b1) h) b1 1 (by decide) (by decide),
    True.intro⟩

private theorem branch036 (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) (b1 : A ⟨3,2,2,3⟩) : False := by
  apply u.cut (entries u b0) .p33
  exact ⟨
    fun h => u.one (.step (.step .start b1) h) 0 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 0 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b1) 3 rfl (by decide),
    fun h => u.one (.step (.step .start b1) h) 1 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b1) 2 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 1 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 0 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b1) 2 rfl (by decide),
    fun h => u.one (.step (.step .start b1) h) 2 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b1) 3 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b0) 1 rfl (by decide),
    fun h => u.one (.step (.step .start b1) h) 3 rfl (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b1) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step .start h) b1) 3 rfl (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start b1) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) h) b1) 3 rfl (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b1) h 1 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) h) b1) 3 rfl (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 1 (by decide) (by decide),
    fun h => u.cyc (.step .start b1) h 2 (by decide) (by decide),
    fun h => u.one (.step (.step .start b1) h) 3 rfl (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b1) h 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step .start b1) h) h 0 (by decide) (by decide),
    fun h => u.cyc (.step (.step (.step .start b0) h) b1) h 0 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b0) h) b1) 2 rfl (by decide),
    fun h => u.one (.step (.step .start h) b1) 2 rfl (by decide),
    fun h => u.one (.step (.step .start b1) h) 2 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b0) h) b1) 2 rfl (by decide),
    fun h => u.cyc (.step .start b1) h 0 (by decide) (by decide),
    fun h => u.cyc (.step .start b1) h 2 (by decide) (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b1) 3 rfl (by decide),
    fun h => u.one (.step (.step (.step .start b1) h) b1) 2 rfl (by decide),
    True.intro⟩

theorem impossible (u : Rules A 4) (b0 : A ⟨0,1,0,1⟩) : False := by
  apply u.cut (entries u b0) .x1
  exact ⟨
    fun h => branch001 u b0 h,
    fun h => branch008 u b0 h,
    fun h => branch009 u b0 h,
    fun h => branch016 u b0 h,
    fun h => branch017 u b0 h,
    fun h => branch018 u b0 h,
    fun h => branch019 u b0 h,
    fun h => branch024 u b0 h,
    fun h => branch025 u b0 h,
    fun h => branch026 u b0 h,
    fun h => branch029 u b0 h,
    fun h => branch030 u b0 h,
    fun h => branch031 u b0 h,
    fun h => branch034 u b0 h,
    fun h => branch035 u b0 h,
    fun h => branch036 u b0 h,
    True.intro⟩

end VierRegeln.TafelPaar
