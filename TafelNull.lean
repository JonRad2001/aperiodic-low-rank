import VierRegeln

/-!
Konkrete Ausschlusszeugen für 0100, erzeugt mit VierZertifikat.js.
Die Beweise verwenden die gewöhnliche Lean-Kernelprüfung.
Alle endlichen Auswertungen laufen im Kernel.
-/
namespace VierRegeln.TafelNull
variable {A : Row → Prop}

def choices : List Row :=
  [⟨0,1,0,0⟩,⟨0,1,0,1⟩,⟨0,1,0,2⟩,⟨0,1,0,3⟩,⟨0,1,1,0⟩,⟨0,1,1,1⟩,
   ⟨0,1,1,2⟩,⟨0,1,1,3⟩,⟨0,1,2,0⟩,⟨0,1,2,1⟩,⟨0,1,2,2⟩,⟨0,1,2,3⟩,
   ⟨0,1,3,0⟩,⟨0,1,3,1⟩,⟨0,1,3,2⟩,⟨0,1,3,3⟩,⟨2,1,0,0⟩,⟨2,1,0,1⟩,
   ⟨2,1,0,2⟩,⟨2,1,0,3⟩,⟨2,1,2,0⟩,⟨2,1,2,1⟩,⟨2,1,2,2⟩,⟨2,1,2,3⟩,
   ⟨2,1,3,0⟩,⟨2,1,3,2⟩,⟨2,1,3,3⟩,⟨3,1,0,0⟩,⟨3,1,0,2⟩,⟨3,1,0,3⟩,
   ⟨3,1,1,0⟩,⟨3,1,1,3⟩,⟨3,1,2,0⟩,⟨3,1,2,2⟩,⟨3,1,2,3⟩,⟨3,1,3,0⟩,
   ⟨3,1,3,2⟩,⟨3,1,3,3⟩]

private theorem rows00 (u : Rules A 4) (b0 : A ⟨0,1,0,0⟩) (k l : I)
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

private theorem rows01 (_u : Rules A 4) (_b0 : A ⟨0,1,0,0⟩) (k l : I)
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

private theorem rows02 (u : Rules A 4) (b0 : A ⟨0,1,0,0⟩) (k l : I)
    (h : A ⟨0,2,k,l⟩) : (⟨0,2,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim

private theorem rows03 (u : Rules A 4) (b0 : A ⟨0,1,0,0⟩) (k l : I)
    (h : A ⟨0,3,k,l⟩) : (⟨0,3,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim

private theorem rows10 (u : Rules A 4) (b0 : A ⟨0,1,0,0⟩) (k l : I)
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

private theorem rows11 (u : Rules A 4) (b0 : A ⟨0,1,0,0⟩) (k l : I)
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

private theorem rows12 (u : Rules A 4) (b0 : A ⟨0,1,0,0⟩) (k l : I)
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
  · exact (u.one (.step (.step (.step .start h) h) b0) 0 rfl (by decide)).elim

private theorem rows13 (u : Rules A 4) (b0 : A ⟨0,1,0,0⟩) (k l : I)
    (h : A ⟨1,3,k,l⟩) : (⟨1,3,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start b0) h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc .start h 0 (by decide) (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) h) 3 rfl (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 1 (by decide) (by decide)).elim
  · exact (u.one (.step (.step .start h) h) 3 rfl (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start b0) h) h 1 (by decide) (by decide)).elim
  · exact (u.one (.step (.step (.step .start h) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) h) 3 rfl (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start h) h) h 2 (by decide) (by decide)).elim
  · exact (u.one (.step (.step .start h) h) 3 rfl (by decide)).elim

private theorem rows20 (u : Rules A 4) (b0 : A ⟨0,1,0,0⟩) (k l : I)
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
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.cyc (.step .start h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc .start h 0 (by decide) (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim

private theorem rows21 (u : Rules A 4) (b0 : A ⟨0,1,0,0⟩) (k l : I)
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
  · exact (u.one (.step (.step (.step .start h) h) h) 1 rfl (by decide)).elim
  · decide
  · decide

private theorem rows22 (u : Rules A 4) (b0 : A ⟨0,1,0,0⟩) (k l : I)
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

private theorem rows23 (u : Rules A 4) (b0 : A ⟨0,1,0,0⟩) (k l : I)
    (h : A ⟨2,3,k,l⟩) : (⟨2,3,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact (u.cyc (.step (.step .start h) b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step (.step .start b0) h) b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start h) b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start h) b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc .start h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start h) h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 1 (by decide) (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.cyc (.step .start h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start h) h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 2 (by decide) (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim

private theorem rows30 (u : Rules A 4) (b0 : A ⟨0,1,0,0⟩) (k l : I)
    (h : A ⟨3,0,k,l⟩) : (⟨3,0,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact (u.cyc (.step .start h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 0 (by decide) (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.cyc (.step (.step .start b0) h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc .start h 0 (by decide) (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.cyc (.step (.step .start b0) h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.cyc (.step .start h) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start b0) h 0 (by decide) (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim

private theorem rows31 (u : Rules A 4) (b0 : A ⟨0,1,0,0⟩) (k l : I)
    (h : A ⟨3,1,k,l⟩) : (⟨3,1,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · decide
  · exact (u.one (.step (.step (.step .start b0) h) h) 1 rfl (by decide)).elim
  · decide
  · decide
  · decide
  · exact (u.one (.step (.step .start h) h) 1 rfl (by decide)).elim
  · exact (u.one (.step (.step (.step .start h) h) h) 1 rfl (by decide)).elim
  · decide
  · decide
  · exact (u.one (.step (.step (.step .start b0) h) h) 1 rfl (by decide)).elim
  · decide
  · decide
  · decide
  · exact (u.one (.step (.step .start h) h) 1 rfl (by decide)).elim
  · decide
  · decide

private theorem rows32 (u : Rules A 4) (b0 : A ⟨0,1,0,0⟩) (k l : I)
    (h : A ⟨3,2,k,l⟩) : (⟨3,2,k,l⟩ : Row) ∈ choices := by
  revert h l k
  apply all4 <;> apply all4 <;> intro h
  · exact (u.cyc (.step (.step .start h) b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc .start h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 0 (by decide) (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.cyc (.step (.step (.step .start b0) h) b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start h) h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step (.step .start h) h) h 1 (by decide) (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.cyc (.step (.step .start h) b0) h 0 (by decide) (by decide)).elim
  · exact (u.one (.step (.step (.step .start b0) h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim
  · exact (u.cyc (.step (.step .start h) b0) h 0 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 1 (by decide) (by decide)).elim
  · exact (u.cyc (.step .start h) h 2 (by decide) (by decide)).elim
  · exact (u.one (.step (.step .start h) b0) 0 rfl (by decide)).elim

private theorem rows33 (u : Rules A 4) (b0 : A ⟨0,1,0,0⟩) (k l : I)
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

theorem entries (u : Rules A 4) (b0 : A ⟨0,1,0,0⟩) : Listed A choices := by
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

theorem impossible (u : Rules A 4) (b0 : A ⟨0,1,0,0⟩) : False := by
  apply u.cut (entries u b0) .x2
  exact True.intro

end VierRegeln.TafelNull
