namespace C8Skeleton.ContactMask
open Finset Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def forced286Chart : Graph := [126, 101, 123, 101, 101, 31, 159, 64]
def forced286Roots : Finset (Fin 8) := {1,3,4}
def forced286Paths : List (ContactPath 4) := [⟨0,1,373633544⟩, ⟨0,2,610488584⟩, ⟨0,3,910500104⟩, ⟨0,4,1177886984⟩, ⟨0,5,1415782664⟩, ⟨0,6,1683169544⟩, ⟨0,7,1983193352⟩, ⟨1,2,642068504⟩, ⟨1,3,910499864⟩, ⟨1,4,1177886744⟩, ⟨1,5,1415782424⟩, ⟨1,6,1683169304⟩, ⟨1,7,1983193112⟩, ⟨2,3,910495784⟩, ⟨2,4,1177882664⟩, ⟨2,5,1415774504⟩, ⟨2,6,1683161384⟩, ⟨2,7,1983189032⟩, ⟨3,4,1176834104⟩, ⟨3,5,1415712824⟩, ⟨3,6,1683099704⟩, ⟨3,7,1984041016⟩, ⟨4,5,1398935624⟩, ⟨4,6,1666322504⟩, ⟨4,7,1982992456⟩, ⟨5,6,1680015704⟩, ⟨5,7,1982992472⟩]
def forced286Bridge (i j : Fin 8) : Nat :=
  if i = 1 ∧ j = 3 then 2471763992 else
  if i = 1 ∧ j = 4 then 2488475672 else
  if i = 3 ∧ j = 1 then 2438209592 else
  if i = 3 ∧ j = 4 then 2488406072 else
  if i = 4 ∧ j = 1 then 2438144072 else
  if i = 4 ∧ j = 3 then 2471628872 else
  0

theorem forced286Upper {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 8 ↪ V)
    (amb : ∀ i j : Fin 8, adj forced286Chart i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ i : Fin 4, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 8)
    (cap : ∀ v, G.degree v ≤ 6) : H.edgeFinset.card ≤ 23 := by
  have len : forced286Chart.length = 8 := by decide +kernel
  have high : ∀ i : Fin 8, adj forced286Chart i.val 8 = false ∧
      adj forced286Chart i.val 9 = false := by decide +kernel
  have zero : OutsideZero (k := 4) forced286Chart := by decide +kernel
  have hpaths : forced286Paths.all (fun p => cycleWitness
      (oneOutsideGraph forced286Chart p.left p.right) p.cycle) = true := by decide +kernel
  have forms : ∀ s ∈ pairedMaskBank forced286Chart 6 forced286Paths,
      ∃ j ∈ forced286Roots, s = {j} := by decide +kernel
  refine singleton_clique_stock_bound (k := 4) forced286Chart c len high amb hpair sub strong
    cover free 6 23 cap forced286Roots ?_ ?_ ?_
  · intro i x off e
    have hi := (mem_contacts c x i).mpr e
    have use : (contacts H c x).Nonempty := ⟨i,hi⟩
    have ht := actual_mask_in_bank (k := 4) forced286Chart c x off len amb zero hpair sub strong
      free 6 cap forced286Paths (fun t hp => List.all_eq_true.mp hpaths t hp)
      _ (pairedMaskBank_complete forced286Chart 6 forced286Paths) use
    obtain ⟨j,hj,he⟩ := forms _ ht
    have hin := true_subset (k := 4) c x sub hi
    rw [he] at hin
    have eq := mem_singleton.mp hin
    subst j
    exact ⟨hj,he⟩
  · intro i hi j hj ij non
    have test : ∀ a ∈ forced286Roots, ∀ b ∈ forced286Roots, a ≠ b →
      adj forced286Chart a.val b.val = false →
      cycleWitness (twoOutsideGraph (k := 4) forced286Chart [a] [b] true) (forced286Bridge a b) = true := by
      decide +kernel
    exact ⟨forced286Bridge i j, test i hi j hj ij non⟩
  · decide +kernel

#print axioms forced286Upper
end C8Skeleton.ContactMask
