import MathProofs.HasseJump.BagLeafWeaveRoute

/-! # Consuming any finite number of independent input blocks

Peel one component to a genuine split before moving on to the next.
The continuation for an extra copy receives its actual side tree, even
when the slot is inactive. A split already obtained in another component
does not need to be recomputed.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many
open Finset Guide Interior Interior.Weave

variable {m n k : ℕ} {D A : Fin m → Area n} {p q r a b : Fin m → Slot n}

def inputs (D A : Fin m → Area n) (k : ℕ) (p : Fin m → Slot n)
    (g : Fin m → GuideTree n) := ∀ i, Feed (D i) (A i) k (p i) (g i)

def paired (p a b : Fin m → Slot n) (i : Fin m) := consume (p i) (a i) (b i)

def peelList {P : (Fin m → GuideTree n) → Type}
    (ok : ∀ i, follows (p i) (q i) (r i) = true)
    (hl : ∀ i, Reads (q i) (a i)) (hr : ∀ i, Reads (r i) (b i))
    (base : ∀ (g l w : Fin m → GuideTree n), inputs D A k (paired p a b) g →
      (∀ i, Divide (D i) (A i) k (a i) (b i) (g i) (l i) (w i)) → P g)
    (step : ∀ (g h : Fin m → GuideTree n) i B x y, g i = GuideTree.fork B x y → h i = x →
      (∀ j, j ≠ i → h j = g j) → inputs D A k (paired p a b) g →
      inputs D A k (paired p a b) h → Small k y → y.names ∩ A i ⊆ B → P h → P g) :
    (todo : List (Fin m)) → (g l w : Fin m → GuideTree n) → inputs D A k (paired p a b) g →
      (∀ i, i ∉ todo → Divide (D i) (A i) k (a i) (b i) (g i) (l i) (w i)) → P g
  | [], g, l, w, f, ready => base g l w f fun i => ready i (by simp)
  | i :: todo, g, l, w, f, ready => by
    let put (x : GuideTree n) (j : Fin m) := if j = i then x else g j
    have feeds {x} (u : Feed (D i) (A i) k (paired p a b i) x) :
        inputs D A k (paired p a b) (put x) := by
      intro j
      by_cases e : j = i
      · subst j
        simpa [put] using u
      simp only [put,ite_eq_right e]
      exact f j
    have iden : put (g i) = g := by
      funext j
      by_cases e : j = i <;> simp [put,e]
    refine cast (congrArg P iden) (foldFeed (L := D i) (A := A i) (k := k)
      (P := fun x => P (put x)) (ok i) (hl i) (hr i) ?_ ?_ (g i) (f i))
    · intro x y z fx d
      refine peelList ok hl hr base step todo (put x) (fun j => if j = i then y else l j)
        (fun j => if j = i then z else w j) (feeds fx) ?_
      intro j off
      by_cases e : j = i
      · subst j
        simpa [put] using d
      simpa only [put,ite_eq_right e] using ready j (by simp [e,off])
    intro x y B fg fx sm off prev
    exact step (put (.fork B x y)) (put x) i B x y (by simp [put]) (by simp [put]) (fun j ne => by simp [put,ne])
      (feeds fg) (feeds fx) sm off prev

end HasseJump.Frontier.Detour.Leaf.Port.Many
