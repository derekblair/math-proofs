import MathProofs.C6Sharp.Charging

/-! Finite exclusions and charges for the seven remaining chart and degree cases. -/

open Finset

namespace C6Skeleton.ContactMask.C6K3R29Cap5
open C6Skeleton.ContactMask
open Finset Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 30000
abbrev M := Finset (Fin 6)
def chart : Graph := [2, 41, 8, 38, 32, 26]
def paths : List (ContactPath 3) := [⟨0,2,2314502⟩, ⟨0,4,4534534⟩, ⟨2,4,4526886⟩]
theorem len : chart.length = 6 := by decide +kernel
theorem high : ∀ i : Fin 6, adj chart i.val 6 = false ∧ adj chart i.val 7 = false := by decide +kernel
def domain0 : List M := [{1}, {0,1}, {1,2}, {3}, {0,3}, {1,3}, {0,1,3}, {2,3}, {1,2,3}, {1,4}, {3,4}, {1,3,4}, {5}, {0,5}, {1,5}, {0,1,5}, {2,5}, {1,2,5}, {3,5}, {0,3,5}, {1,3,5}, {0,1,3,5}, {2,3,5}, {1,2,3,5}, {4,5}, {1,4,5}, {3,4,5}, {1,3,4,5}]
def price0 (i : Fin 6) : ℕ := (if i ∈ ({1,3,5} : M) then 1 else 0) + (if i ∈ ({1} : M) then 1 else 0)

section
variable {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
  [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 6 ↪ V)
  (amb : ∀ i j : Fin 6, adj chart i.val j.val = true ↔ G.Adj (c i) (c j))
  (hpair : ∀ i : Fin 3, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
  (sub : H ≤ G) (strong : StrongEdges G H)
  (maximum : ∀ N : Finset (V × V), C6MaxMatching.IsMatching H.Adj N → N.card ≤ 3)
  (cover : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
  (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6)
  (cap : ∀ v, G.degree v ≤ 5)

include amb hpair sub strong maximum cover free cap
theorem visit0 (covered : ∀ s : M, ActiveType (k := 3) G H c s → s ∈ domain0) :
    H.edgeFinset.card ≤ 15 := by
  let flag : M := {0,3,5}
  refine bound_from_one_exception (k := 3) chart c amb hpair sub strong cover 5 15 1
    cap domain0 [flag] (fun x off used => covered _ ⟨x,off,used,rfl⟩) ?_
    price0 ?_ (by decide +kernel)
  · intro x y ox oy hx hy
    exact pair_contact_cut (k := 3) len high c ox oy amb free flag flag
      (List.mem_singleton.mp hx) (List.mem_singleton.mp hy) 7693072 (by decide +kernel)
  · have chk : domain0.all (fun s => decide ((potential (k := 3) chart s).card ≤
        (∑ i, if i ∈ s then price0 i else 0) + (if s ∈ [flag] then 1 else 0))) = true := by
      decide +kernel
    exact fun s hs => of_decide_eq_true (List.all_eq_true.mp chk s hs)

theorem upper : H.edgeFinset.card ≤ 15 := by
  have zero : OutsideZero (k := 3) chart := by decide +kernel
  have covered := bank_of_paths (k := 3) chart c len amb zero hpair sub strong free 5 cap
    paths domain0 (by decide +kernel) (by decide +kernel)
  exact visit0 G H c amb hpair sub strong maximum cover free cap covered

end
end C6Skeleton.ContactMask.C6K3R29Cap5
namespace C6Skeleton.ContactMask.C6K3R29Cap6
open C6Skeleton.ContactMask
open Finset Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 30000
abbrev M := Finset (Fin 6)
def chart : Graph := [2, 41, 8, 38, 32, 26]
def paths : List (ContactPath 3) := [⟨0,2,2314502⟩, ⟨0,4,4534534⟩, ⟨2,4,4526886⟩]
theorem len : chart.length = 6 := by decide +kernel
theorem high : ∀ i : Fin 6, adj chart i.val 6 = false ∧ adj chart i.val 7 = false := by decide +kernel
def domain0 : List M := [{1}, {0,1}, {1,2}, {3}, {0,3}, {1,3}, {0,1,3}, {2,3}, {1,2,3}, {1,4}, {3,4}, {1,3,4}, {5}, {0,5}, {1,5}, {0,1,5}, {2,5}, {1,2,5}, {3,5}, {0,3,5}, {1,3,5}, {0,1,3,5}, {2,3,5}, {1,2,3,5}, {4,5}, {1,4,5}, {3,4,5}, {1,3,4,5}]
def price0 (i : Fin 6) : ℕ := (if i ∈ ({1,3,5} : M) then 1 else 0) + (if i ∈ ({1} : M) then 1 else 0)

section
variable {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
  [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 6 ↪ V)
  (amb : ∀ i j : Fin 6, adj chart i.val j.val = true ↔ G.Adj (c i) (c j))
  (hpair : ∀ i : Fin 3, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
  (sub : H ≤ G) (strong : StrongEdges G H)
  (maximum : ∀ N : Finset (V × V), C6MaxMatching.IsMatching H.Adj N → N.card ≤ 3)
  (cover : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
  (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6)
  (cap : ∀ v, G.degree v ≤ 6)

include amb hpair sub strong maximum cover free cap
theorem visit0 (covered : ∀ s : M, ActiveType (k := 3) G H c s → s ∈ domain0) :
    H.edgeFinset.card ≤ 20 := by
  let flag : M := {0,3,5}
  refine bound_from_one_exception (k := 3) chart c amb hpair sub strong cover 6 20 1
    cap domain0 [flag] (fun x off used => covered _ ⟨x,off,used,rfl⟩) ?_
    price0 ?_ (by decide +kernel)
  · intro x y ox oy hx hy
    exact pair_contact_cut (k := 3) len high c ox oy amb free flag flag
      (List.mem_singleton.mp hx) (List.mem_singleton.mp hy) 7693072 (by decide +kernel)
  · have chk : domain0.all (fun s => decide ((potential (k := 3) chart s).card ≤
        (∑ i, if i ∈ s then price0 i else 0) + (if s ∈ [flag] then 1 else 0))) = true := by
      decide +kernel
    exact fun s hs => of_decide_eq_true (List.all_eq_true.mp chk s hs)

theorem upper : H.edgeFinset.card ≤ 20 := by
  have zero : OutsideZero (k := 3) chart := by decide +kernel
  have covered := bank_of_paths (k := 3) chart c len amb zero hpair sub strong free 6 cap
    paths domain0 (by decide +kernel) (by decide +kernel)
  exact visit0 G H c amb hpair sub strong maximum cover free cap covered

end
end C6Skeleton.ContactMask.C6K3R29Cap6
namespace C6Skeleton.ContactMask.C6K4R0Cap5
open C6Skeleton.ContactMask
open Finset Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 30000
abbrev M := Finset (Fin 8)
def chart : Graph := [2, 169, 72, 22, 168, 18, 132, 82]
def paths : List (ContactPath 4) := [⟨0,2,2519304⟩, ⟨0,3,3428616⟩, ⟨0,5,5517576⟩, ⟨0,6,6435080⟩, ⟨0,7,7614728⟩, ⟨1,2,2311448⟩, ⟨1,3,3303192⟩, ⟨1,6,6767384⟩, ⟨1,7,7742232⟩, ⟨2,3,3241512⟩, ⟨2,4,4526888⟩, ⟨2,5,5338664⟩, ⟨2,6,6755112⟩, ⟨3,4,4678200⟩, ⟨3,5,5534008⟩, ⟨3,7,7622968⟩, ⟨4,6,6755144⟩, ⟨4,7,7742280⟩, ⟨5,6,6435160⟩, ⟨5,7,7614808⟩, ⟨6,7,7418472⟩]
theorem len : chart.length = 8 := by decide +kernel
theorem high : ∀ i : Fin 8, adj chart i.val 8 = false ∧ adj chart i.val 9 = false := by decide +kernel
def domain0 : List M := [{1}, {0,1}, {1,4}, {0,1,4}, {1,5}, {1,4,5}, {3,6}, {2,7}]
def price0 (i : Fin 8) : ℕ := (if i ∈ ({1,3,7} : M) then 1 else 0) + (if i ∈ ({1} : M) then 1 else 0)
def domain1 : List M := [{1}, {0,4}, {1,4}, {2,7}]
def domain2 : List M := [{1}, {0,4}, {1,4}, {3,6}]
def domain3 : List M := [{1}, {0,4}, {1,4}, {3,6}, {2,7}]
def pivot3 : M := {3,6}
def bans3 : List (M × Nat) := [({2,7},9922610)]
theorem absent3 : domain3.filter (fun t => decide (t ≠ pivot3)) = domain1 := by decide +kernel
theorem present3 : domain3.filter (fun t => decide (t ∉ bans3.map Prod.fst)) = domain2 := by decide +kernel
def domain4 : List M := [{1}, {0,1}, {0,4}, {1,4}, {0,1,4}, {1,5}, {1,4,5}, {3,6}, {2,7}]
def pivot4 : M := {0,4}
def bans4 : List (M × Nat) := [({0,1},9516160), ({0,1,4},9516160), ({1,5},8673552), ({1,4,5},8688912)]
theorem absent4 : domain4.filter (fun t => decide (t ≠ pivot4)) = domain0 := by decide +kernel
theorem present4 : domain4.filter (fun t => decide (t ∉ bans4.map Prod.fst)) = domain3 := by decide +kernel

section
variable {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
  [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 8 ↪ V)
  (amb : ∀ i j : Fin 8, adj chart i.val j.val = true ↔ G.Adj (c i) (c j))
  (hpair : ∀ i : Fin 4, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
  (sub : H ≤ G) (strong : StrongEdges G H)
  (maximum : ∀ N : Finset (V × V), C6MaxMatching.IsMatching H.Adj N → N.card ≤ 4)
  (cover : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
  (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6)
  (cap : ∀ v, G.degree v ≤ 5)

include amb hpair sub strong maximum cover free cap
theorem visit0 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain0) :
    H.edgeFinset.card ≤ 15 := by
  refine bound_from_contact_dual (k := 4) chart c amb hpair sub strong cover 5 15 cap
    domain0 (fun x off used => covered _ ⟨x,off,used,rfl⟩) price0 ?_ (by decide +kernel)
  have chk : domain0.all (fun s => decide ((potential (k := 4) chart s).card ≤
    ∑ i, if i ∈ s then price0 i else 0)) = true := by decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp chk s hs)
theorem visit1 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain1) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain1 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit2 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain2) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain2 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit3 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain3) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain3 pivot3 bans3
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent3] at cut
    exact visit1 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present3] at cut
    exact visit2 G H c amb hpair sub strong maximum cover free cap cut
theorem visit4 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain4) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain4 pivot4 bans4
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent4] at cut
    exact visit0 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present4] at cut
    exact visit3 G H c amb hpair sub strong maximum cover free cap cut

theorem upper : H.edgeFinset.card ≤ 15 := by
  have zero : OutsideZero (k := 4) chart := by decide +kernel
  have covered := bank_of_paths (k := 4) chart c len amb zero hpair sub strong free 5 cap
    paths domain4 (by decide +kernel) (by decide +kernel)
  exact visit4 G H c amb hpair sub strong maximum cover free cap covered

end
end C6Skeleton.ContactMask.C6K4R0Cap5
namespace C6Skeleton.ContactMask.C6K4R1Cap5
open C6Skeleton.ContactMask
open Finset Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 30000
abbrev M := Finset (Fin 8)
def chart : Graph := [18, 169, 72, 22, 169, 18, 132, 82]
def paths : List (ContactPath 4) := [⟨0,2,2519304⟩, ⟨0,3,3428616⟩, ⟨0,5,5517576⟩, ⟨0,6,6435080⟩, ⟨0,7,7614728⟩, ⟨1,2,2310168⟩, ⟨1,3,3303192⟩, ⟨1,6,6766616⟩, ⟨1,7,7742232⟩, ⟨2,3,3241512⟩, ⟨2,4,4199208⟩, ⟨2,5,5338664⟩, ⟨2,6,6755112⟩, ⟨3,4,4678200⟩, ⟨3,5,5505336⟩, ⟨3,7,7602488⟩, ⟨4,6,6754376⟩, ⟨4,7,7742280⟩, ⟨5,6,6435160⟩, ⟨5,7,7602520⟩, ⟨6,7,7418472⟩]
theorem len : chart.length = 8 := by decide +kernel
theorem high : ∀ i : Fin 8, adj chart i.val 8 = false ∧ adj chart i.val 9 = false := by decide +kernel
def domain0 : List M := [{1}, {4}, {1,4}, {1,4,5}, {2,7}]
def domain1 : List M := [{1}, {4}, {1,4}, {1,4,5}, {3,6}]
def domain2 : List M := [{1}, {4}, {1,4}, {1,4,5}, {3,6}, {2,7}]
def pivot2 : M := {3,6}
def bans2 : List (M × Nat) := [({2,7},9922610)]
theorem absent2 : domain2.filter (fun t => decide (t ≠ pivot2)) = domain0 := by decide +kernel
theorem present2 : domain2.filter (fun t => decide (t ∉ bans2.map Prod.fst)) = domain1 := by decide +kernel
def domain3 : List M := [{1}, {4}, {1,4}, {4,5}, {2,7}]
def domain4 : List M := [{1}, {4}, {1,4}, {4,5}, {3,6}]
def domain5 : List M := [{1}, {4}, {1,4}, {4,5}, {3,6}, {2,7}]
def pivot5 : M := {3,6}
def bans5 : List (M × Nat) := [({2,7},9922610)]
theorem absent5 : domain5.filter (fun t => decide (t ≠ pivot5)) = domain3 := by decide +kernel
theorem present5 : domain5.filter (fun t => decide (t ∉ bans5.map Prod.fst)) = domain4 := by decide +kernel
def domain6 : List M := [{1}, {4}, {1,4}, {4,5}, {1,4,5}, {3,6}, {2,7}]
def pivot6 : M := {4,5}
def bans6 : List (M × Nat) := [({1,4,5},4741392)]
theorem absent6 : domain6.filter (fun t => decide (t ≠ pivot6)) = domain2 := by decide +kernel
theorem present6 : domain6.filter (fun t => decide (t ∉ bans6.map Prod.fst)) = domain5 := by decide +kernel
def domain7 : List M := [{1}, {4}, {1,4}, {1,5}, {2,7}]
def domain8 : List M := [{1}, {4}, {1,4}, {1,5}, {3,6}]
def domain9 : List M := [{1}, {4}, {1,4}, {1,5}, {3,6}, {2,7}]
def pivot9 : M := {3,6}
def bans9 : List (M × Nat) := [({2,7},9922610)]
theorem absent9 : domain9.filter (fun t => decide (t ≠ pivot9)) = domain7 := by decide +kernel
theorem present9 : domain9.filter (fun t => decide (t ∉ bans9.map Prod.fst)) = domain8 := by decide +kernel
def domain10 : List M := [{1}, {4}, {1,4}, {1,5}, {4,5}, {1,4,5}, {3,6}, {2,7}]
def pivot10 : M := {1,5}
def bans10 : List (M × Nat) := [({4,5},4806672), ({1,4,5},4806672)]
theorem absent10 : domain10.filter (fun t => decide (t ≠ pivot10)) = domain6 := by decide +kernel
theorem present10 : domain10.filter (fun t => decide (t ∉ bans10.map Prod.fst)) = domain9 := by decide +kernel
def domain11 : List M := [{1}, {4}, {1,4}, {0,1,4}, {2,7}]
def domain12 : List M := [{1}, {4}, {1,4}, {0,1,4}, {3,6}]
def domain13 : List M := [{1}, {4}, {1,4}, {0,1,4}, {3,6}, {2,7}]
def pivot13 : M := {3,6}
def bans13 : List (M × Nat) := [({2,7},9922610)]
theorem absent13 : domain13.filter (fun t => decide (t ≠ pivot13)) = domain11 := by decide +kernel
theorem present13 : domain13.filter (fun t => decide (t ∉ bans13.map Prod.fst)) = domain12 := by decide +kernel
def domain14 : List M := [{1}, {4}, {1,4}, {0,1,4}, {1,5}, {4,5}, {1,4,5}, {3,6}, {2,7}]
def pivot14 : M := {0,1,4}
def bans14 : List (M × Nat) := [({1,5},8673552), ({4,5},8688912), ({1,4,5},8688912)]
theorem absent14 : domain14.filter (fun t => decide (t ≠ pivot14)) = domain10 := by decide +kernel
theorem present14 : domain14.filter (fun t => decide (t ∉ bans14.map Prod.fst)) = domain13 := by decide +kernel
def domain15 : List M := [{1}, {4}, {0,4}, {1,4}, {2,7}]
def domain16 : List M := [{1}, {4}, {0,4}, {1,4}, {3,6}]
def domain17 : List M := [{1}, {4}, {0,4}, {1,4}, {3,6}, {2,7}]
def pivot17 : M := {3,6}
def bans17 : List (M × Nat) := [({2,7},9922610)]
theorem absent17 : domain17.filter (fun t => decide (t ≠ pivot17)) = domain15 := by decide +kernel
theorem present17 : domain17.filter (fun t => decide (t ∉ bans17.map Prod.fst)) = domain16 := by decide +kernel
def domain18 : List M := [{1}, {4}, {0,4}, {1,4}, {0,1,4}, {1,5}, {4,5}, {1,4,5}, {3,6}, {2,7}]
def pivot18 : M := {0,4}
def bans18 : List (M × Nat) := [({0,1,4},9516160), ({1,5},8673552), ({4,5},8688912), ({1,4,5},8688912)]
theorem absent18 : domain18.filter (fun t => decide (t ≠ pivot18)) = domain14 := by decide +kernel
theorem present18 : domain18.filter (fun t => decide (t ∉ bans18.map Prod.fst)) = domain17 := by decide +kernel
def domain19 : List M := [{1}, {0,1}, {4}, {1,4}, {2,7}]
def domain20 : List M := [{1}, {0,1}, {4}, {1,4}, {3,6}]
def domain21 : List M := [{1}, {0,1}, {4}, {1,4}, {3,6}, {2,7}]
def pivot21 : M := {3,6}
def bans21 : List (M × Nat) := [({2,7},9922610)]
theorem absent21 : domain21.filter (fun t => decide (t ≠ pivot21)) = domain19 := by decide +kernel
theorem present21 : domain21.filter (fun t => decide (t ∉ bans21.map Prod.fst)) = domain20 := by decide +kernel
def domain22 : List M := [{1}, {0,1}, {4}, {0,4}, {1,4}, {0,1,4}, {1,5}, {4,5}, {1,4,5}, {3,6}, {2,7}]
def pivot22 : M := {0,1}
def bans22 : List (M × Nat) := [({0,4},9712000), ({0,1,4},9712000), ({1,5},8492352), ({4,5},8476992), ({1,4,5},8492352)]
theorem absent22 : domain22.filter (fun t => decide (t ≠ pivot22)) = domain18 := by decide +kernel
theorem present22 : domain22.filter (fun t => decide (t ∉ bans22.map Prod.fst)) = domain21 := by decide +kernel

section
variable {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
  [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 8 ↪ V)
  (amb : ∀ i j : Fin 8, adj chart i.val j.val = true ↔ G.Adj (c i) (c j))
  (hpair : ∀ i : Fin 4, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
  (sub : H ≤ G) (strong : StrongEdges G H)
  (maximum : ∀ N : Finset (V × V), C6MaxMatching.IsMatching H.Adj N → N.card ≤ 4)
  (cover : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
  (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6)
  (cap : ∀ v, G.degree v ≤ 5)

include amb hpair sub strong maximum cover free cap
theorem visit0 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain0) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain0 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit1 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain1) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain1 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit2 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain2) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain2 pivot2 bans2
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent2] at cut
    exact visit0 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present2] at cut
    exact visit1 G H c amb hpair sub strong maximum cover free cap cut
theorem visit3 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain3) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain3 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit4 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain4) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain4 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit5 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain5) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain5 pivot5 bans5
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent5] at cut
    exact visit3 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present5] at cut
    exact visit4 G H c amb hpair sub strong maximum cover free cap cut
theorem visit6 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain6) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain6 pivot6 bans6
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent6] at cut
    exact visit2 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present6] at cut
    exact visit5 G H c amb hpair sub strong maximum cover free cap cut
theorem visit7 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain7) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain7 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit8 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain8) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain8 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit9 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain9) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain9 pivot9 bans9
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent9] at cut
    exact visit7 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present9] at cut
    exact visit8 G H c amb hpair sub strong maximum cover free cap cut
theorem visit10 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain10) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain10 pivot10 bans10
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent10] at cut
    exact visit6 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present10] at cut
    exact visit9 G H c amb hpair sub strong maximum cover free cap cut
theorem visit11 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain11) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain11 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit12 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain12) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain12 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit13 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain13) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain13 pivot13 bans13
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent13] at cut
    exact visit11 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present13] at cut
    exact visit12 G H c amb hpair sub strong maximum cover free cap cut
theorem visit14 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain14) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain14 pivot14 bans14
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent14] at cut
    exact visit10 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present14] at cut
    exact visit13 G H c amb hpair sub strong maximum cover free cap cut
theorem visit15 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain15) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain15 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit16 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain16) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain16 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit17 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain17) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain17 pivot17 bans17
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent17] at cut
    exact visit15 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present17] at cut
    exact visit16 G H c amb hpair sub strong maximum cover free cap cut
theorem visit18 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain18) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain18 pivot18 bans18
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent18] at cut
    exact visit14 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present18] at cut
    exact visit17 G H c amb hpair sub strong maximum cover free cap cut
theorem visit19 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain19) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain19 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit20 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain20) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain20 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit21 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain21) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain21 pivot21 bans21
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent21] at cut
    exact visit19 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present21] at cut
    exact visit20 G H c amb hpair sub strong maximum cover free cap cut
theorem visit22 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain22) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain22 pivot22 bans22
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent22] at cut
    exact visit18 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present22] at cut
    exact visit21 G H c amb hpair sub strong maximum cover free cap cut

theorem upper : H.edgeFinset.card ≤ 15 := by
  have zero : OutsideZero (k := 4) chart := by decide +kernel
  have covered := bank_of_paths (k := 4) chart c len amb zero hpair sub strong free 5 cap
    paths domain22 (by decide +kernel) (by decide +kernel)
  exact visit22 G H c amb hpair sub strong maximum cover free cap covered

end
end C6Skeleton.ContactMask.C6K4R1Cap5
namespace C6Skeleton.ContactMask.C6K4R2Cap5
open C6Skeleton.ContactMask
open Finset Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 30000
abbrev M := Finset (Fin 8)
def chart : Graph := [130, 41, 56, 86, 44, 86, 168, 65]
def paths : List (ContactPath 4) := [⟨0,1,1271560⟩, ⟨0,2,2371848⟩, ⟨0,3,3297544⟩, ⟨0,4,4337928⟩, ⟨0,5,5386504⟩, ⟨0,7,7745800⟩, ⟨1,2,2442008⟩, ⟨1,3,3567640⟩, ⟨1,4,4530968⟩, ⟨1,5,5664792⟩, ⟨1,6,6628120⟩, ⟨2,3,3232808⟩, ⟨2,4,4526888⟩, ⟨2,5,5321768⟩, ⟨2,6,6624040⟩, ⟨2,7,7344936⟩, ⟨3,4,4346168⟩, ⟨3,6,6750520⟩, ⟨3,7,7754040⟩, ⟨4,5,5321288⟩, ⟨4,6,6624072⟩, ⟨4,7,7746120⟩, ⟨5,6,6750552⟩, ⟨5,7,7745880⟩, ⟨6,7,7345000⟩]
theorem len : chart.length = 8 := by decide +kernel
theorem high : ∀ i : Fin 8, adj chart i.val 8 = false ∧ adj chart i.val 9 = false := by decide +kernel
def domain0 : List M := [{3}, {5}, {3,5}, {1,7}]
def domain1 : List M := [{3}, {5}, {3,5}, {0,6}]
def domain2 : List M := [{3}, {5}, {3,5}, {0,6}, {1,7}]
def pivot2 : M := {0,6}
def bans2 : List (M × Nat) := [({1,7},8812816)]
theorem absent2 : domain2.filter (fun t => decide (t ≠ pivot2)) = domain0 := by decide +kernel
theorem present2 : domain2.filter (fun t => decide (t ∉ bans2.map Prod.fst)) = domain1 := by decide +kernel

section
variable {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
  [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 8 ↪ V)
  (amb : ∀ i j : Fin 8, adj chart i.val j.val = true ↔ G.Adj (c i) (c j))
  (hpair : ∀ i : Fin 4, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
  (sub : H ≤ G) (strong : StrongEdges G H)
  (maximum : ∀ N : Finset (V × V), C6MaxMatching.IsMatching H.Adj N → N.card ≤ 4)
  (cover : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
  (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6)
  (cap : ∀ v, G.degree v ≤ 5)

include amb hpair sub strong maximum cover free cap
theorem visit0 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain0) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain0 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit1 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain1) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain1 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit2 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain2) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain2 pivot2 bans2
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent2] at cut
    exact visit0 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present2] at cut
    exact visit1 G H c amb hpair sub strong maximum cover free cap cut

theorem upper : H.edgeFinset.card ≤ 15 := by
  have zero : OutsideZero (k := 4) chart := by decide +kernel
  have covered := bank_of_paths (k := 4) chart c len amb zero hpair sub strong free 5 cap
    paths domain2 (by decide +kernel) (by decide +kernel)
  exact visit2 G H c amb hpair sub strong maximum cover free cap covered

end
end C6Skeleton.ContactMask.C6K4R2Cap5
namespace C6Skeleton.ContactMask.C6K4R4Cap5
open C6Skeleton.ContactMask
open Finset Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 30000
abbrev M := Finset (Fin 8)
def chart : Graph := [130, 41, 24, 86, 44, 82, 168, 65]
def paths : List (ContactPath 4) := [⟨0,1,1271560⟩, ⟨0,2,2371848⟩, ⟨0,3,3428616⟩, ⟨0,4,4337928⟩, ⟨0,5,5517576⟩, ⟨0,7,7745800⟩, ⟨1,2,2311448⟩, ⟨1,3,3567640⟩, ⟨1,4,4547352⟩, ⟨1,5,5664792⟩, ⟨1,6,6636312⟩, ⟨2,3,3232808⟩, ⟨2,4,4526888⟩, ⟨2,5,5321768⟩, ⟨2,6,6624040⟩, ⟨2,7,7344936⟩, ⟨3,6,6750520⟩, ⟨3,7,7754040⟩, ⟨4,5,5321288⟩, ⟨4,6,6624072⟩, ⟨4,7,7746120⟩, ⟨5,6,6750552⟩, ⟨5,7,7745880⟩, ⟨6,7,7345000⟩]
theorem len : chart.length = 8 := by decide +kernel
theorem high : ∀ i : Fin 8, adj chart i.val 8 = false ∧ adj chart i.val 9 = false := by decide +kernel
def domain0 : List M := [{3}, {3,4}, {3,5}, {0,6}, {1,7}]
def price0 (i : Fin 8) : ℕ := (if i ∈ ({1,3,6} : M) then 1 else 0) + (if i ∈ ({3} : M) then 1 else 0)

section
variable {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
  [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 8 ↪ V)
  (amb : ∀ i j : Fin 8, adj chart i.val j.val = true ↔ G.Adj (c i) (c j))
  (hpair : ∀ i : Fin 4, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
  (sub : H ≤ G) (strong : StrongEdges G H)
  (maximum : ∀ N : Finset (V × V), C6MaxMatching.IsMatching H.Adj N → N.card ≤ 4)
  (cover : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
  (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6)
  (cap : ∀ v, G.degree v ≤ 5)

include amb hpair sub strong maximum cover free cap
theorem visit0 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain0) :
    H.edgeFinset.card ≤ 15 := by
  refine bound_from_contact_dual (k := 4) chart c amb hpair sub strong cover 5 15 cap
    domain0 (fun x off used => covered _ ⟨x,off,used,rfl⟩) price0 ?_ (by decide +kernel)
  have chk : domain0.all (fun s => decide ((potential (k := 4) chart s).card ≤
    ∑ i, if i ∈ s then price0 i else 0)) = true := by decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp chk s hs)

theorem upper : H.edgeFinset.card ≤ 15 := by
  have zero : OutsideZero (k := 4) chart := by decide +kernel
  have covered := bank_of_paths (k := 4) chart c len amb zero hpair sub strong free 5 cap
    paths domain0 (by decide +kernel) (by decide +kernel)
  exact visit0 G H c amb hpair sub strong maximum cover free cap covered

end
end C6Skeleton.ContactMask.C6K4R4Cap5
namespace C6Skeleton.ContactMask.C6K4R6Cap5
open C6Skeleton.ContactMask
open Finset Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 30000
abbrev M := Finset (Fin 8)
def chart : Graph := [130, 41, 24, 70, 36, 82, 168, 65]
def paths : List (ContactPath 4) := [⟨0,1,1271560⟩, ⟨0,2,2380040⟩, ⟨0,3,3559688⟩, ⟨0,4,4337928⟩, ⟨0,5,5648648⟩, ⟨0,7,7745800⟩, ⟨1,2,2319640⟩, ⟨1,3,3567640⟩, ⟨1,4,4547352⟩, ⟨1,5,5664792⟩, ⟨2,3,3232808⟩, ⟨2,4,4526888⟩, ⟨2,6,6624040⟩, ⟨2,7,7344936⟩, ⟨3,6,6750520⟩, ⟨3,7,7754040⟩, ⟨4,5,5321288⟩, ⟨4,6,6493512⟩, ⟨4,7,7746120⟩, ⟨5,6,6750552⟩, ⟨5,7,7745880⟩, ⟨6,7,7345000⟩]
theorem len : chart.length = 8 := by decide +kernel
theorem high : ∀ i : Fin 8, adj chart i.val 8 = false ∧ adj chart i.val 9 = false := by decide +kernel
def domain0 : List M := [{2,5}, {0,6}, {1,6}, {1,7}]
def domain1 : List M := [{2,5}, {3,5}, {1,7}]
def domain2 : List M := [{2,5}, {3,5}, {0,6}]
def domain3 : List M := [{2,5}, {3,5}, {0,6}, {1,7}]
def pivot3 : M := {0,6}
def bans3 : List (M × Nat) := [({1,7},8812816)]
theorem absent3 : domain3.filter (fun t => decide (t ≠ pivot3)) = domain1 := by decide +kernel
theorem present3 : domain3.filter (fun t => decide (t ∉ bans3.map Prod.fst)) = domain2 := by decide +kernel
def domain4 : List M := [{2,5}, {3,5}, {0,6}, {1,6}, {1,7}]
def pivot4 : M := {3,5}
def bans4 : List (M × Nat) := [({1,6},9852977)]
theorem absent4 : domain4.filter (fun t => decide (t ≠ pivot4)) = domain0 := by decide +kernel
theorem present4 : domain4.filter (fun t => decide (t ∉ bans4.map Prod.fst)) = domain3 := by decide +kernel
def domain5 : List M := [{3,4}, {0,6}, {1,6}, {1,7}]
def domain6 : List M := [{3,4}, {3,5}, {1,7}]
def domain7 : List M := [{3,4}, {3,5}, {0,6}]
def domain8 : List M := [{3,4}, {3,5}, {0,6}, {1,7}]
def pivot8 : M := {0,6}
def bans8 : List (M × Nat) := [({1,7},8812816)]
theorem absent8 : domain8.filter (fun t => decide (t ≠ pivot8)) = domain6 := by decide +kernel
theorem present8 : domain8.filter (fun t => decide (t ∉ bans8.map Prod.fst)) = domain7 := by decide +kernel
def domain9 : List M := [{3,4}, {3,5}, {0,6}, {1,6}, {1,7}]
def pivot9 : M := {3,5}
def bans9 : List (M × Nat) := [({1,6},9852977)]
theorem absent9 : domain9.filter (fun t => decide (t ≠ pivot9)) = domain5 := by decide +kernel
theorem present9 : domain9.filter (fun t => decide (t ∉ bans9.map Prod.fst)) = domain8 := by decide +kernel
def domain10 : List M := [{3,4}, {2,5}, {3,5}, {0,6}, {1,6}, {1,7}]
def pivot10 : M := {3,4}
def bans10 : List (M × Nat) := [({2,5},9783346)]
theorem absent10 : domain10.filter (fun t => decide (t ≠ pivot10)) = domain4 := by decide +kernel
theorem present10 : domain10.filter (fun t => decide (t ∉ bans10.map Prod.fst)) = domain9 := by decide +kernel

section
variable {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
  [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 8 ↪ V)
  (amb : ∀ i j : Fin 8, adj chart i.val j.val = true ↔ G.Adj (c i) (c j))
  (hpair : ∀ i : Fin 4, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
  (sub : H ≤ G) (strong : StrongEdges G H)
  (maximum : ∀ N : Finset (V × V), C6MaxMatching.IsMatching H.Adj N → N.card ≤ 4)
  (cover : ∀ ⦃x y : V⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
  (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6)
  (cap : ∀ v, G.degree v ≤ 5)

include amb hpair sub strong maximum cover free cap
theorem visit0 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain0) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain0 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit1 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain1) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain1 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit2 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain2) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain2 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit3 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain3) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain3 pivot3 bans3
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent3] at cut
    exact visit1 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present3] at cut
    exact visit2 G H c amb hpair sub strong maximum cover free cap cut
theorem visit4 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain4) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain4 pivot4 bans4
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent4] at cut
    exact visit0 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present4] at cut
    exact visit3 G H c amb hpair sub strong maximum cover free cap cut
theorem visit5 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain5) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain5 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit6 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain6) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain6 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit7 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain7) :
    H.edgeFinset.card ≤ 15 := by
  exact graph_pair_stock_of_maximum (k := 4) chart c amb hpair sub strong maximum 5 15
    cap domain7 (fun x off used => covered _ ⟨x,off,used,rfl⟩) (by decide +kernel)
theorem visit8 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain8) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain8 pivot8 bans8
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent8] at cut
    exact visit6 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present8] at cut
    exact visit7 G H c amb hpair sub strong maximum cover free cap cut
theorem visit9 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain9) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain9 pivot9 bans9
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent9] at cut
    exact visit5 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present9] at cut
    exact visit8 G H c amb hpair sub strong maximum cover free cap cut
theorem visit10 (covered : ∀ s : M, ActiveType (k := 4) G H c s → s ∈ domain10) :
    H.edgeFinset.card ≤ 15 := by
  have cut := split_active_from_codes (k := 4) (H := H) len high amb free domain10 pivot10 bans10
    covered (by decide +kernel)
  rcases cut with cut | cut
  · rw [absent10] at cut
    exact visit4 G H c amb hpair sub strong maximum cover free cap cut
  · rw [present10] at cut
    exact visit9 G H c amb hpair sub strong maximum cover free cap cut

theorem upper : H.edgeFinset.card ≤ 15 := by
  have zero : OutsideZero (k := 4) chart := by decide +kernel
  have covered := bank_of_paths (k := 4) chart c len amb zero hpair sub strong free 5 cap
    paths domain10 (by decide +kernel) (by decide +kernel)
  exact visit10 G H c amb hpair sub strong maximum cover free cap covered

end
end C6Skeleton.ContactMask.C6K4R6Cap5
