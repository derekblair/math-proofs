namespace C8Skeleton.ContactMask.Early2621Cap6
open C8Skeleton.ContactMask
open Finset Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 30000
abbrev M := Finset (Fin 8)
def chart : Graph := [86, 1, 41, 132, 33, 84, 161, 72]
def paths : List (ContactPath 4) := [⟨0,2,594957320⟩, ⟨0,4,1164390920⟩, ⟨0,6,1731351560⟩, ⟨1,3,929374232⟩, ⟨1,5,1450385432⟩, ⟨1,7,1931821080⟩, ⟨2,3,929382440⟩, ⟨2,5,1409708840⟩, ⟨3,4,1159751480⟩, ⟨3,7,1985217080⟩, ⟨4,5,1450385480⟩, ⟨4,7,1931829320⟩, ⟨5,6,1731331160⟩, ⟨6,7,1931821160⟩]
theorem len : chart.length = 8 := by decide +kernel
theorem high : ∀ i : Fin 8, adj chart i.val 8 = false ∧ adj chart i.val 9 = false := by decide +kernel
def domain0 : List M := [{0}, {0,1}, {0,3}, {0,5}, {0,3,5}, {2,6}, {3,6}, {2,4,6}, {0,7}, {2,7}, {0,5,7}]
def domain1 : List M := [{0}, {0,5}, {3,6}, {1,2,4,6}, {2,7}]
def price1 (i : Fin 8) : ℕ := (if i ∈ ({0,2,3} : M) then 1 else 0) + (if i ∈ ({0} : M) then 1 else 0)
def domain2 : List M := [{0}, {0,1}, {0,3}, {0,5}, {0,3,5}, {2,6}, {3,6}, {2,4,6}, {1,2,4,6}, {0,7}, {2,7}, {0,5,7}]
def pivot2 : M := {1,2,4,6}
def bans2 : List (M × Nat) := [({0,1},409416201), ({0,3},844398857), ({0,3,5},844398857), ({2,6},1699221545), ({2,4,6},1699221545), ({0,7},1985118473), ({0,5,7},1985118473)]
theorem absent2 : domain2.filter (fun t => decide (t ≠ pivot2)) = domain0 := by decide +kernel
theorem present2 : domain2.filter (fun t => decide (t ∉ bans2.map Prod.fst)) = domain1 := by decide +kernel
def domain3 : List M := [{0}, {0,5}, {1,2,6}, {3,6}, {2,7}]
def domain4 : List M := [{0}, {0,1}, {0,3}, {0,5}, {0,3,5}, {2,6}, {1,2,6}, {3,6}, {2,4,6}, {1,2,4,6}, {0,7}, {2,7}, {0,5,7}]
def pivot4 : M := {1,2,6}
def bans4 : List (M × Nat) := [({0,1},409416201), ({0,3},844529929), ({0,3,5},844529929), ({2,6},1745896745), ({2,4,6},1164447785), ({1,2,4,6},1164451865), ({0,7},1985118473), ({0,5,7},1985118473)]
theorem absent4 : domain4.filter (fun t => decide (t ≠ pivot4)) = domain2 := by decide +kernel
theorem present4 : domain4.filter (fun t => decide (t ∉ bans4.map Prod.fst)) = domain3 := by decide +kernel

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
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 6 23
    cap domain0 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit1 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain1) :
    H.edgeFinset.card ≤ 23 := by
  let flag : M := {1,2,4,6}
  refine bound_from_one_exception (k := 4) chart c amb hpair sub strong cover 6 23 3
    cap domain1 [flag] (fun x off used => covered _ ⟨x,off,used,rfl⟩) ?_
    price1 ?_ (by decide +kernel)
  · intro x y ox oy hx hy
    exact pair_contact_cut (k := 4) len high c ox oy amb free flag flag
      (List.mem_singleton.mp hx) (List.mem_singleton.mp hy) 1749360665 (by decide +kernel)
  · have chk : domain1.all (fun s => decide ((potential (k := 4) chart s).card ≤
        (∑ i, if i ∈ s then price1 i else 0) + (if s ∈ [flag] then 3 else 0))) = true := by
      decide +kernel
    exact fun s hs => of_decide_eq_true (List.all_eq_true.mp chk s hs)
theorem visit2 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain2) :
    H.edgeFinset.card ≤ 23 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain2 pivot2 bans2
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent2] at cut
    exact visit0 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present2] at cut
    exact visit1 G H c amb hpair sub strong maximum cover free cap cut
theorem visit3 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain3) :
    H.edgeFinset.card ≤ 23 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 6 23
    cap domain3 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit4 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain4) :
    H.edgeFinset.card ≤ 23 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain4 pivot4 bans4
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent4] at cut
    exact visit2 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present4] at cut
    exact visit3 G H c amb hpair sub strong maximum cover free cap cut

theorem upper : H.edgeFinset.card ≤ 23 := by
  have zero : OutsideZero (k := 4) chart := by decide +kernel
  have covered := bank_of_paths (k := 4) chart c len amb zero hpair sub strong free 6 cap
    paths domain4 (by decide +kernel) (by decide +kernel)
  exact visit4 G H c amb hpair sub strong maximum cover free cap covered

#print axioms upper
end
end C8Skeleton.ContactMask.Early2621Cap6
