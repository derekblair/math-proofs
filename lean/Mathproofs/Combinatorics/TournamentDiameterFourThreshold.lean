import Mathproofs.Combinatorics.TournamentDiameterFourMixedOriginalLabels
import Mathproofs.Combinatorics.TournamentDiameterFourSharpness

/-! The exact universal host threshold, combining the original-label
upper bound and the cyclic lower bound. -/
namespace Sumner.DiameterFour

open Sumner.MedianOrders (Tournament)

/-- The universal containment property at source order n and host order m.
    The numbered presentation quantifies every graph and every orientation. -/
def DiameterFourUniversalAt (n m : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin n)) (A : Fin n → Fin n → Prop)
    (B : Fin m → Fin m → Prop), G.IsTree → G.diam ≤ 4 →
    (∀ u v, G.Adj u v ↔ A u v ∨ A v u) →
    (∀ u v, A u v → ¬ A v u) → Tournament B →
    ∃ f : Fin n ↪ Fin m, ∀ u v, A u v → B (f u) (f v)

/-- Exactly 2n−2 vertices are necessary and sufficient, for every n≥2.
    In particular, every smaller host order fails the universal property. -/
theorem diameter_four_exact_threshold (n m : ℕ) (hn : 2 ≤ n) :
    DiameterFourUniversalAt n m ↔ 2*n-2 ≤ m := by
  classical
  constructor
  · intro all
    by_contra! h
    have small : m ≤ 2*n-3 := by omega
    let c : Fin n := ⟨0,by omega⟩
    have hn' : 2 ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hn
    obtain ⟨G,A,B,tree,diam,orient,asymm,TB,avoid⟩ :=
      diameter_four_sharp_lower c hn'
    have small' : m ≤ 2*Fintype.card (Fin n)-3 := by simpa only [Fintype.card_fin] using small
    let e : Fin m ↪ Fin (2*Fintype.card (Fin n)-3) :=
      ⟨Fin.castLE small',by
        intro x y h
        have hv := congrArg (fun z : Fin (2*Fintype.card (Fin n)-3) => z.val) h
        exact Fin.ext hv⟩
    let C x y := B (e x) (e y)
    have TC : Tournament C := ⟨fun x => TB.irrefl (e x),
      fun h => TB.asymm h,fun h => TB.complete (fun he => h (e.injective he))⟩
    obtain ⟨f,hf⟩ := all G A C tree (diam.trans (by decide : 2 ≤ 4)) orient asymm TC
    exact avoid ⟨f.trans e,hf⟩
  · intro h G A B tree diam orient asymm T
    let host : Finset (Fin m) := Finset.univ
    have order : 2 ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hn
    have budget : 2*Fintype.card (Fin n)-2 ≤ host.card := by simpa [host] using h
    obtain ⟨f,hf⟩ := oriented_tree_diameter_four_sharp_host tree diam order A
      orient (fun {u v} => asymm u v) B T host budget
    let e : ↥host ↪ Fin m := ⟨Subtype.val,by intro x y h; exact Subtype.ext h⟩
    exact ⟨f.trans e,hf⟩

#print axioms Sumner.DiameterFour.diameter_four_exact_threshold

end Sumner.DiameterFour
