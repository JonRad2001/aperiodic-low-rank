import FuenfRandZweiDrei

/-!
Volkov B2 für beliebig viele Zustände, falls wenigstens ein Buchstabe
höchstens fünf verschiedene Bilder besitzt. Die Induktion über echte
Quotienten verlangt nicht, dass die Buchstaben idempotent sind.

Die Reduktion bei höchstens drei Minimalpunkten benutzt den Satz von
Qwert-ly aus PR 353562. Weitere Quellen, Beweise und Abgrenzung des
Resultats in FuenfRang.md, FuenfRand.md, VierPaar.md und Schranken.md.
-/

namespace Fuenf
open Bildpaar Atomordnung Hindernis ZweiUnten Finset
variable {n k c : ℕ} {d : Aut n k} {π : Fin n → Fin c}
  {E R : Fin n → Fin n → Prop} {a : Fin k} {x z : Fin n}

theorem Basis.impossible (b : Basis d a π E R) (orient : (L R).card ≤ (high R).card) :
    False := b.no_four (b.four_only orient) orient

lemma quotient_image (π : Fin n → Fin c) (onto : Function.Surjective π)
    (e : Aut c k) (run : ∀ w i, π (act d w i) = act e w (π i)) (a : Fin k) :
    (Img e a).card ≤ (Img d a).card := by
  have sub : Img e a ⊆ (Img d a).image π := by
    intro t ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    obtain ⟨i,rfl⟩ := onto j
    exact mem_image.mpr ⟨d i a,in_img _ _ _,run [a] i⟩
  exact le_trans (card_le_card sub) card_image_le

/-- Der Rang-fünf-Satz für Volkovs B2. -/
theorem rank_five (d : Aut n k) (hn : 1 ≤ n) (hs : Strong d) (ha : Aperiodic d)
    (a : Fin k) (small : (univ.image (fun i => d i a)).card ≤ 5) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset d w := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_contra bad
    have f : Failure d := ⟨hn,hs,ha,bad⟩
    obtain ⟨E,atom⟩ := atom_exists d f.size
    obtain ⟨c,π,less,onto,cls⟩ := number_blocks atom.1 atom.2.2.1
    have hom (b i j) (h : π i = π j) : π (d i b) = π (d j b) :=
      (cls _ _).mpr (atom.2.1 b _ _ ((cls _ _).mp h))
    obtain ⟨e,es,ea,run⟩ := Vierer.quotient_action hs ha π onto hom
    have pos : 1 ≤ c := Fin.pos (π ⟨0,hn⟩)
    have bound := le_trans (quotient_image (d := d) π onto e run a) small
    obtain ⟨u,cost,i,one⟩ := ih c less e pos es ea bound
    have p : Blocks d E π := by
      refine ⟨atom.1,atom.2.1,onto,cls,⟨u,cost,i,fun x => (run u x).trans (one (π x))⟩,?_⟩
      intro j G hG
      obtain ⟨v,len,hit⟩ := route es j G hG
      exact ⟨v,len,_,hit,fun x hx => by rw [run,hx]⟩
    obtain ⟨R,o⟩ := order_exists ha atom
    have b : Basis d a π E R := ⟨f,atom,p,o,small⟩
    rcases le_total (L R).card (high R).card with h | h
    · exact b.impossible h
    · exact b.dual.impossible h

/-- Konsequenz für jedes mögliche Gegenbeispiel. -/
theorem all_large (f : Failure d) (a : Fin k) : 6 ≤ (Img d a).card := by
  by_contra low
  exact f.bad (rank_five d f.pos f.strong f.ap a (show (Img d a).card ≤ 5 by omega))

end Fuenf

