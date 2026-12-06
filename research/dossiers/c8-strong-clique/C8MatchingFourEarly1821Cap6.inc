namespace C8Skeleton.ContactMask.Early1821Cap6
open C8Skeleton.ContactMask
open Finset Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 30000
abbrev M := Finset (Fin 8)
def chart : Graph := [86, 17, 89, 20, 175, 16, 133, 80]
def paths : List (ContactPath 4) := [⟨0,3,845627656⟩, ⟨0,7,1982021896⟩, ⟨1,2,591880216⟩, ⟨1,3,880156696⟩, ⟨1,5,1417027608⟩, ⟨1,6,1732452376⟩, ⟨1,7,1982021656⟩, ⟨2,7,1979794216⟩, ⟨3,5,1417019960⟩, ⟨3,6,1732313656⟩, ⟨3,7,1979793976⟩, ⟨5,7,1981813848⟩]
theorem len : chart.length = 8 := by decide +kernel
theorem high : ∀ i : Fin 8, adj chart i.val 8 = false ∧ adj chart i.val 9 = false := by decide +kernel
def domain0 : List M := [{0}, {0,1}, {2}, {0,2}, {2,3}, {0,5}, {2,5}, {0,2,5}, {0,6}, {2,6}, {0,2,6}, {5,6}, {0,5,6}, {2,5,6}, {0,2,5,6}]
def price0 (i : Fin 8) : ℕ := (if i ∈ ({0,2,5} : M) then 1 else 0) + (if i ∈ ({0} : M) then 1 else 0)

section
variable {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
  [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 8 ↪ V)
  (amb : ∀ i j : Fin 8, adj chart i.val j.val = true ↔ G.Adj (c i) (c j))
  (hpair : ∀ i : Fin 4, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
  (sub : H ≤ G) (strong : StrongEdges G H)
  (maximum : ∀ N : Finset (V × V), C8MaxMatching.IsMatching H.Adj N → N.card ≤ 4)
  (cover : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
  (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 8)
  (cap : ∀ v, G.degree v ≤ 6)

include amb hpair sub strong maximum cover free cap
theorem visit0 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain0) :
    H.edgeFinset.card ≤ 23 := by
  refine bound_from_contact_dual (k := 4) chart c amb hpair sub strong cover 6 23 cap
    domain0 (fun x off used => covered _ ⟨x,off,used,rfl⟩) price0 ?_ (by decide +kernel)
  have chk : domain0.all (fun s => decide ((potential (k := 4) chart s).card ≤
    ∑ i, if i ∈ s then price0 i else 0)) = true := by decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp chk s hs)

theorem upper : H.edgeFinset.card ≤ 23 := by
  have zero : OutsideZero (k := 4) chart := by decide +kernel
  have covered := bank_of_paths (k := 4) chart c len amb zero hpair sub strong free 6 cap
    paths domain0 (by decide +kernel) (by decide +kernel)
  exact visit0 G H c amb hpair sub strong maximum cover free cap covered

#print axioms upper
end
end C8Skeleton.ContactMask.Early1821Cap6
