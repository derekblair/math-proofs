import C8FixedContactDual

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_464_6_g : Graph := [342, 1, 169, 516, 161, 276, 129, 340, 673, 264]
def types_464_6_paths : List (ContactPath 5) := [⟨0,2,597185546⟩, ⟨0,3,846746634⟩, ⟨0,4,1166619146⟩, ⟨0,6,1737044490⟩, ⟨0,8,2301776906⟩, ⟨0,9,2557760010⟩, ⟨1,2,663044122⟩, ⟨1,3,965025818⟩, ⟨1,4,1199906842⟩, ⟨1,5,1486037018⟩, ⟨1,6,1732583450⟩, ⟨1,7,2022907930⟩, ⟨1,8,2269454362⟩, ⟨1,9,2468691994⟩, ⟨2,3,965034026⟩, ⟨2,4,1166499882⟩, ⟨2,5,1409848106⟩, ⟨2,6,1736785962⟩, ⟨2,7,1946719018⟩, ⟨2,8,2236047402⟩, ⟨3,4,1159760186⟩, ⟨3,5,1483997754⟩, ⟨3,6,1730185530⟩, ⟨3,7,2018771514⟩, ⟨3,9,2555642426⟩, ⟨4,5,1486037066⟩, ⟨4,6,1736777802⟩, ⟨4,7,2022907978⟩, ⟨4,8,2233950282⟩, ⟨4,9,2468831306⟩, ⟨5,6,1619604058⟩, ⟨5,8,2301756506⟩, ⟨5,9,2557739610⟩, ⟨6,7,2022908010⟩, ⟨6,8,2269454442⟩, ⟨6,9,2468692074⟩, ⟨7,8,2301756538⟩, ⟨7,9,2555642490⟩, ⟨8,9,2468692106⟩]
def types_464_6_bank : List (Finset (Fin 10)) := [{0}, {0,1}, {0,5}, {0,7}, {0,5,7}, {3,8}, {2,9}]
theorem types_464_6_sound : ∀ p ∈ types_464_6_paths,
    cycleWitness (oneOutsideGraph types_464_6_g p.left p.right) p.cycle = true := by
  have check : types_464_6_paths.all
      (fun p => cycleWitness (oneOutsideGraph types_464_6_g p.left p.right) p.cycle) = true := by
    decide +kernel
  intro p hp
  exact List.all_eq_true.mp check p hp
theorem types_464_6_complete : ∀ s : Finset (Fin 10),
    maskPossible (k := 5) types_464_6_g 6 types_464_6_paths s →
      (potential (k := 5) types_464_6_g s).Nonempty → s ∈ types_464_6_bank := by
  decide +kernel
#print axioms types_464_6_sound
#print axioms types_464_6_complete

def types_464_6_w (i : Fin 10) : Nat := weightAt (k := 5) 293 i + weightAt (k := 5) 1 i

theorem types_464_6_upper {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 10 ↪ V)
    (amb : ∀ i j : Fin 10, adj types_464_6_g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin 5, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (cap : ∀ v, G.degree v ≤ 6) : H.edgeFinset.card ≤ 23 := by
  have len : types_464_6_g.length = 10 := by decide +kernel
  have zero : OutsideZero (k := 5) types_464_6_g := by decide +kernel
  refine bound_from_contact_dual (k := 5) types_464_6_g c amb hpair sub strong cover
    6 23 cap types_464_6_bank ?_ types_464_6_w ?_ (by decide +kernel)
  · intro x off used
    exact actual_mask_in_bank types_464_6_g c x off len amb zero hpair sub strong free
      6 cap types_464_6_paths types_464_6_sound types_464_6_bank types_464_6_complete used
  · intro s hs
    have check : types_464_6_bank.all (fun t => decide
        ((potential (k := 5) types_464_6_g t).card ≤ ∑ i, if i ∈ t then types_464_6_w i else 0)) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp check s hs)
#print axioms types_464_6_upper
end C8Skeleton.ContactMask
