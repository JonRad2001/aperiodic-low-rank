import FuenfRang
import Kongruenzen
import Mathlib.Data.List.Dedup
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Conjugate
import Mathlib.Tactic.Push

/-!
# Short reset words for aperiodic automata with a letter of small rank

All statements use only `Fin`, lists and iteration. A word `w` acts on a state `q`
by `w.foldl δ q`. The general bound `n - 1` for strongly connected aperiodic
automata (Volkov, https://arxiv.org/abs/2508.15655, conjecture B2) stays open.
-/

namespace LowRank

variable {n k c : ℕ}

/-- Every state can be reached from every state. -/
def Strong (δ : Fin n → Fin k → Fin n) : Prop :=
  ∀ p q, ∃ w : List (Fin k), w.foldl δ p = q

/-- The powers of the action of each word stabilize. -/
def Aperiodic (δ : Fin n → Fin k → Fin n) : Prop :=
  ∀ w : List (Fin k), ∃ m : ℕ, (fun q => w.foldl δ q)^[m] = (fun q => w.foldl δ q)^[m + 1]

/-- Some word of length at most `n - 1` sends all states to one state. -/
def ShortReset (δ : Fin n → Fin k → Fin n) : Prop :=
  ∃ w : List (Fin k), w.length ≤ n - 1 ∧ ∃ q, ∀ p, w.foldl δ p = q

/-- One letter with at most five different images suffices for the bound `n - 1`. -/
theorem rank_five (δ : Fin n → Fin k → Fin n) (hn : 1 ≤ n) (hs : Strong δ)
    (ha : Aperiodic δ) (a : Fin k)
    (small : (Finset.univ.image fun q => δ q a).card ≤ 5) : ShortReset δ :=
  Fuenf.rank_five δ hn hs ha a small

theorem it_eq (f : Fin n → Fin n) (i : ℕ) : Lift.it f i = f^[i] := by
  induction i with
  | zero => rfl
  | succ i ih => funext x; simp [Lift.it, ih, Function.iterate_succ_apply']

theorem zahl_eq (p : Fin n → Prop) [DecidablePred p] :
    Lift.zahl p = (Finset.univ.filter p).card := by
  have h : Finset.univ.filter p = (Lift.liste p).toFinset := by
    ext x; simp [Lift.mem]
  rw [h, List.toFinset_card_of_nodup (Lift.nd p)]
  rfl

/-- The size condition on the classes of a quotient map. One class has at most
three states, or every class has at most five. -/
def SmallClasses (π : Fin n → Fin c) : Prop :=
  (∃ t, (Finset.univ.filter fun q => π q = t).card ≤ 3) ∨
    ∀ t, (Finset.univ.filter fun q => π q = t).card ≤ 5

/-- For a congruence with small classes, every single class can be merged by a
word of length at most `n - c`, where `c` is the number of classes. -/
theorem merge_class (δ : Fin n → Fin k → Fin n) (hs : Strong δ) (ha : Aperiodic δ)
    (π : Fin n → Fin c) (onto : Function.Surjective π)
    (stable : ∀ p q r, π p = π q → π (δ p r) = π (δ q r))
    (small : SmallClasses π) (t : Fin c) :
    ∃ w : List (Fin k), w.length + c ≤ n ∧ ∃ q, ∀ p, π p = t → w.foldl δ p = q := by
  refine Lift.endlich δ π hs ?_ stable onto ?_ t
  · intro w
    obtain ⟨m, h⟩ := ha w
    exact ⟨m, by rw [it_eq, it_eq]; exact h⟩
  · simpa only [SmallClasses, zahl_eq] using small

theorem run_quotient {δ : Fin n → Fin k → Fin n} {ε : Fin c → Fin k → Fin c}
    {π : Fin n → Fin c} (hom : ∀ p r, π (δ p r) = ε (π p) r) (w : List (Fin k)) (p : Fin n) :
    π (w.foldl δ p) = w.foldl ε (π p) := by
  induction w generalizing p with
  | nil => rfl
  | cons r w ih => simp only [List.foldl_cons, ih, hom]

theorem strong_quotient {δ : Fin n → Fin k → Fin n} {ε : Fin c → Fin k → Fin c}
    {π : Fin n → Fin c} (onto : Function.Surjective π)
    (hom : ∀ p r, π (δ p r) = ε (π p) r) (hs : Strong δ) : Strong ε := by
  intro s t
  obtain ⟨p, rfl⟩ := onto s
  obtain ⟨q, rfl⟩ := onto t
  obtain ⟨w, h⟩ := hs p q
  exact ⟨w, by rw [← run_quotient hom, h]⟩

theorem aperiodic_quotient {δ : Fin n → Fin k → Fin n} {ε : Fin c → Fin k → Fin c}
    {π : Fin n → Fin c} (onto : Function.Surjective π)
    (hom : ∀ p r, π (δ p r) = ε (π p) r) (ha : Aperiodic δ) : Aperiodic ε := by
  intro w
  obtain ⟨m, h⟩ := ha w
  have semi : Function.Semiconj π (fun q => w.foldl δ q) (fun q => w.foldl ε q) :=
    fun p => run_quotient hom w p
  refine ⟨m, funext fun s => ?_⟩
  obtain ⟨p, rfl⟩ := onto s
  rw [← (semi.iterate_right m).eq p, ← (semi.iterate_right (m + 1)).eq p, h]

/-- The bound `n - 1` passes from a quotient with small classes to the automaton. -/
theorem lift_short (δ : Fin n → Fin k → Fin n) (hs : Strong δ) (ha : Aperiodic δ)
    (ε : Fin c → Fin k → Fin c) (π : Fin n → Fin c) (onto : Function.Surjective π)
    (hom : ∀ p r, π (δ p r) = ε (π p) r) (small : SmallClasses π)
    (short : ShortReset ε) : ShortReset δ := by
  obtain ⟨v, hv, t, ht⟩ := short
  obtain ⟨w, hw, q, hq⟩ := merge_class δ hs ha π onto
    (fun x y r e => by rw [hom, hom, e]) small t
  have pos : 1 ≤ c := Fin.pos t
  refine ⟨v ++ w, by rw [List.length_append]; omega, q, fun p => ?_⟩
  rw [List.foldl_append]
  exact hq _ (by rw [run_quotient hom, ht])

/-- Both results together. The letter of rank at most five is only needed in a
quotient with small classes. The automaton itself may have large ranks throughout. -/
theorem quotient_rank_five (δ : Fin n → Fin k → Fin n) (hs : Strong δ) (ha : Aperiodic δ)
    (ε : Fin c → Fin k → Fin c) (hc : 1 ≤ c) (π : Fin n → Fin c)
    (onto : Function.Surjective π) (hom : ∀ p r, π (δ p r) = ε (π p) r)
    (small : SmallClasses π) (a : Fin k)
    (rank : (Finset.univ.image fun q => ε q a).card ≤ 5) : ShortReset δ :=
  lift_short δ hs ha ε π onto hom small
    (rank_five ε hc (strong_quotient onto hom hs) (aperiodic_quotient onto hom ha) a rank)

/-- What a smallest counterexample to the open bound would have to look like.
All its letters have rank at least six. For every congruence other than equality,
all classes have at least four states and some class has at least six. -/
theorem smallest_counterexample (δ : Fin n → Fin k → Fin n) (hn : 1 ≤ n) (hs : Strong δ)
    (ha : Aperiodic δ) (bad : ¬ ShortReset δ)
    (min : ∀ (m : ℕ) (ε : Fin m → Fin k → Fin m), 1 ≤ m → m < n →
      Strong ε → Aperiodic ε → ShortReset ε) :
    (∀ a, 6 ≤ (Finset.univ.image fun q => δ q a).card) ∧
    ∀ (c : ℕ) (π : Fin n → Fin c), c < n → Function.Surjective π →
      (∀ p q r, π p = π q → π (δ p r) = π (δ q r)) →
      (∀ t, 4 ≤ (Finset.univ.filter fun q => π q = t).card) ∧
      ∃ t, 6 ≤ (Finset.univ.filter fun q => π q = t).card := by
  refine ⟨fun a => ?_, fun c π less onto stable => ?_⟩
  · by_contra low
    exact bad (rank_five δ hn hs ha a (by omega))
  · have large : ¬ SmallClasses π := by
      intro small
      let ε : Fin c → Fin k → Fin c := fun t r => π (δ (Function.surjInv onto t) r)
      have hom (p r) : π (δ p r) = ε (π p) r :=
        stable _ _ r (Function.surjInv_eq onto (π p)).symm
      exact bad (lift_short δ hs ha ε π onto hom small
        (min c ε (Fin.pos (π ⟨0, hn⟩)) less (strong_quotient onto hom hs)
          (aperiodic_quotient onto hom ha)))
    unfold SmallClasses at large
    push Not at large
    exact ⟨fun t => large.1 t, large.2.imp fun t h => h⟩

end LowRank
