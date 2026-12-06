import C8ContactDualTable

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_1_17_g : Graph := [350, 1, 345, 5, 357, 16, 405, 64, 597, 256]
def types_1_17_paths : List (ContactPath 5) := [⟨0,5,1418076938⟩, ⟨0,7,1988371210⟩, ⟨0,9,2556699402⟩, ⟨1,3,847659034⟩, ⟨1,4,1214394394⟩, ⟨1,5,1418076186⟩, ⟨1,6,1749168154⟩, ⟨1,7,1988370458⟩, ⟨1,8,2252484634⟩, ⟨1,9,2556698650⟩, ⟨2,5,1418068778⟩, ⟨2,7,1988363050⟩, ⟨2,9,2556691242⟩, ⟨3,5,1418076218⟩, ⟨3,7,1988370490⟩, ⟨3,9,2556698682⟩, ⟨4,7,1988243530⟩, ⟨4,9,2556571722⟩, ⟨5,6,1747125338⟩, ⟨5,7,1988232282⟩, ⟨5,8,2250441818⟩, ⟨5,9,2556560474⟩, ⟨6,9,2554474602⟩, ⟨7,8,2216887930⟩, ⟨7,9,2554463866⟩]
def types_1_17_bank : List (Finset (Fin 10)) := [{0}, {0,1}, {2}, {0,2}, {1,2}, {0,1,2}, {0,3}, {2,3}, {0,2,3}, {4}, {0,4}, {2,4}, {0,2,4}, {3,4}, {0,3,4}, {2,3,4}, {0,2,3,4}, {4,5}, {6}, {0,6}, {2,6}, {0,2,6}, {3,6}, {0,3,6}, {2,3,6}, {0,2,3,6}, {4,6}, {0,4,6}, {2,4,6}, {0,2,4,6}, {3,4,6}, {0,3,4,6}, {2,3,4,6}, {0,2,3,4,6}, {6,7}, {8}, {0,8}, {2,8}, {0,2,8}, {3,8}, {0,3,8}, {2,3,8}, {0,2,3,8}, {4,8}, {0,4,8}, {2,4,8}, {0,2,4,8}, {3,4,8}, {0,3,4,8}, {2,3,4,8}, {0,2,3,4,8}, {6,8}, {0,6,8}, {2,6,8}, {0,2,6,8}, {3,6,8}, {0,3,6,8}, {2,3,6,8}, {0,2,3,6,8}, {4,6,8}, {0,4,6,8}, {2,4,6,8}, {0,2,4,6,8}, {3,4,6,8}, {0,3,4,6,8}, {2,3,4,6,8}, {0,2,3,4,6,8}, {8,9}]
theorem types_1_17_sound : ∀ p ∈ types_1_17_paths,
    cycleWitness (oneOutsideGraph types_1_17_g p.left p.right) p.cycle = true := by
  have check : types_1_17_paths.all
      (fun p => cycleWitness (oneOutsideGraph types_1_17_g p.left p.right) p.cycle) = true := by
    decide +kernel
  intro p hp
  exact List.all_eq_true.mp check p hp
theorem types_1_17_complete : ∀ s : Finset (Fin 10),
    maskPossible (k := 5) types_1_17_g 17 types_1_17_paths s →
      (potential (k := 5) types_1_17_g s).Nonempty → s ∈ types_1_17_bank := by
  decide +kernel
#print axioms types_1_17_sound
#print axioms types_1_17_complete
end C8Skeleton.ContactMask

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_1_17_table : List DualRow := [⟨6,340,16⟩, ⟨7,341,16⟩, ⟨8,341,16⟩, ⟨9,349,0⟩, ⟨10,349,0⟩, ⟨11,349,0⟩, ⟨12,349,0⟩, ⟨13,349,0⟩, ⟨14,349,0⟩, ⟨15,349,0⟩, ⟨16,349,0⟩, ⟨17,349,0⟩]
theorem types_1_17_table_checked :
    types_1_17_table.all (fun r => DualRow.check (k := 5) types_1_17_g types_1_17_bank r) = true := by
  decide +kernel

theorem types_1_17_table_upper {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 10 ↪ V)
    (amb : ∀ i j : Fin 10, adj types_1_17_g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin 5, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (r : DualRow) (hr : r ∈ types_1_17_table)
    (cap : ∀ v, G.degree v ≤ r.cap) : H.edgeFinset.card ≤ capTarget r.cap := by
  have len : types_1_17_g.length = 10 := by decide +kernel
  have zero : OutsideZero (k := 5) types_1_17_g := by decide +kernel
  exact cap_table_bound (k := 5) types_1_17_g c len amb zero hpair sub strong cover free
    types_1_17_paths types_1_17_sound types_1_17_bank types_1_17_complete r cap
    (List.all_eq_true.mp types_1_17_table_checked r hr)

#print axioms types_1_17_table_checked
#print axioms types_1_17_table_upper
end C8Skeleton.ContactMask

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_94_17_g : Graph := [350, 1, 345, 21, 365, 16, 405, 64, 597, 256]
def types_94_17_paths : List (ContactPath 5) := [⟨0,5,1418076938⟩, ⟨0,7,1988375050⟩, ⟨0,9,2556703242⟩, ⟨1,2,677654554⟩, ⟨1,3,881205274⟩, ⟨1,4,1214394394⟩, ⟨1,5,1418076186⟩, ⟨1,6,1749229594⟩, ⟨1,7,1984110618⟩, ⟨1,8,2252546074⟩, ⟨1,9,2554535962⟩, ⟨2,5,1418068778⟩, ⟨2,7,1988374570⟩, ⟨2,9,2556702762⟩, ⟨3,5,1418076218⟩, ⟨3,7,1988370490⟩, ⟨3,9,2556698682⟩, ⟨4,7,1988243530⟩, ⟨4,9,2556571722⟩, ⟨5,6,1747125338⟩, ⟨5,7,1988232282⟩, ⟨5,8,2250441818⟩, ⟨5,9,2556560474⟩, ⟨6,9,2554536042⟩, ⟨7,8,2217870970⟩, ⟨7,9,2554463866⟩]
def types_94_17_bank : List (Finset (Fin 10)) := [{0}, {0,1}, {2}, {0,2}, {0,3}, {2,3}, {0,2,3}, {4}, {0,4}, {2,4}, {0,2,4}, {3,4}, {0,3,4}, {2,3,4}, {0,2,3,4}, {4,5}, {6}, {0,6}, {2,6}, {0,2,6}, {3,6}, {0,3,6}, {2,3,6}, {0,2,3,6}, {4,6}, {0,4,6}, {2,4,6}, {0,2,4,6}, {3,4,6}, {0,3,4,6}, {2,3,4,6}, {0,2,3,4,6}, {6,7}, {8}, {0,8}, {2,8}, {0,2,8}, {3,8}, {0,3,8}, {2,3,8}, {0,2,3,8}, {4,8}, {0,4,8}, {2,4,8}, {0,2,4,8}, {3,4,8}, {0,3,4,8}, {2,3,4,8}, {0,2,3,4,8}, {6,8}, {0,6,8}, {2,6,8}, {0,2,6,8}, {3,6,8}, {0,3,6,8}, {2,3,6,8}, {0,2,3,6,8}, {4,6,8}, {0,4,6,8}, {2,4,6,8}, {0,2,4,6,8}, {3,4,6,8}, {0,3,4,6,8}, {2,3,4,6,8}, {0,2,3,4,6,8}, {8,9}]
theorem types_94_17_sound : ∀ p ∈ types_94_17_paths,
    cycleWitness (oneOutsideGraph types_94_17_g p.left p.right) p.cycle = true := by
  have check : types_94_17_paths.all
      (fun p => cycleWitness (oneOutsideGraph types_94_17_g p.left p.right) p.cycle) = true := by
    decide +kernel
  intro p hp
  exact List.all_eq_true.mp check p hp
theorem types_94_17_complete : ∀ s : Finset (Fin 10),
    maskPossible (k := 5) types_94_17_g 17 types_94_17_paths s →
      (potential (k := 5) types_94_17_g s).Nonempty → s ∈ types_94_17_bank := by
  decide +kernel
#print axioms types_94_17_sound
#print axioms types_94_17_complete
end C8Skeleton.ContactMask

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_94_17_table : List DualRow := [⟨6,332,0⟩, ⟨7,341,64⟩, ⟨8,349,0⟩, ⟨9,349,0⟩, ⟨10,349,0⟩, ⟨11,349,0⟩, ⟨12,349,0⟩, ⟨13,349,0⟩, ⟨14,349,0⟩, ⟨15,349,0⟩, ⟨16,349,0⟩, ⟨17,349,0⟩]
theorem types_94_17_table_checked :
    types_94_17_table.all (fun r => DualRow.check (k := 5) types_94_17_g types_94_17_bank r) = true := by
  decide +kernel

theorem types_94_17_table_upper {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 10 ↪ V)
    (amb : ∀ i j : Fin 10, adj types_94_17_g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin 5, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (r : DualRow) (hr : r ∈ types_94_17_table)
    (cap : ∀ v, G.degree v ≤ r.cap) : H.edgeFinset.card ≤ capTarget r.cap := by
  have len : types_94_17_g.length = 10 := by decide +kernel
  have zero : OutsideZero (k := 5) types_94_17_g := by decide +kernel
  exact cap_table_bound (k := 5) types_94_17_g c len amb zero hpair sub strong cover free
    types_94_17_paths types_94_17_sound types_94_17_bank types_94_17_complete r cap
    (List.all_eq_true.mp types_94_17_table_checked r hr)

#print axioms types_94_17_table_checked
#print axioms types_94_17_table_upper
end C8Skeleton.ContactMask

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_105_17_g : Graph := [342, 1, 345, 4, 357, 16, 661, 64, 533, 320]
def types_105_17_paths : List (ContactPath 5) := [⟨0,3,847864842⟩, ⟨0,5,1418289674⟩, ⟨0,7,1989689866⟩, ⟨1,2,680935450⟩, ⟨1,3,847536154⟩, ⟨1,4,1217798170⟩, ⟨1,5,1417830426⟩, ⟨1,6,1770266650⟩, ⟨1,7,1984438298⟩, ⟨1,8,2305040410⟩, ⟨1,9,2554732570⟩, ⟨2,5,1418289194⟩, ⟨2,7,1989689386⟩, ⟨3,4,1217790522⟩, ⟨3,5,1417699898⟩, ⟨3,6,1770259002⟩, ⟨3,7,1984430650⟩, ⟨3,8,2305032762⟩, ⟨3,9,2554724922⟩, ⟨4,7,1989681226⟩, ⟨5,6,1770128474⟩, ⟨5,7,1982334042⟩, ⟨5,8,2304902234⟩, ⟨5,9,2552628314⟩, ⟨7,9,2554463866⟩]
def types_105_17_bank : List (Finset (Fin 10)) := [{0}, {0,1}, {2}, {0,2}, {2,3}, {4}, {0,4}, {2,4}, {0,2,4}, {4,5}, {6}, {0,6}, {2,6}, {0,2,6}, {4,6}, {0,4,6}, {2,4,6}, {0,2,4,6}, {6,7}, {0,8}, {2,8}, {0,2,8}, {4,8}, {0,4,8}, {2,4,8}, {0,2,4,8}, {6,8}, {0,6,8}, {2,6,8}, {0,2,6,8}, {4,6,8}, {0,4,6,8}, {2,4,6,8}, {0,2,4,6,8}, {7,8}, {6,7,8}, {0,9}, {2,9}, {0,2,9}, {4,9}, {0,4,9}, {2,4,9}, {0,2,4,9}, {6,9}, {0,6,9}, {2,6,9}, {0,2,6,9}, {4,6,9}, {0,4,6,9}, {2,4,6,9}, {0,2,4,6,9}, {0,8,9}, {2,8,9}, {0,2,8,9}, {4,8,9}, {0,4,8,9}, {2,4,8,9}, {0,2,4,8,9}, {6,8,9}, {0,6,8,9}, {2,6,8,9}, {0,2,6,8,9}, {4,6,8,9}, {0,4,6,8,9}, {2,4,6,8,9}, {0,2,4,6,8,9}]
theorem types_105_17_sound : ∀ p ∈ types_105_17_paths,
    cycleWitness (oneOutsideGraph types_105_17_g p.left p.right) p.cycle = true := by
  have check : types_105_17_paths.all
      (fun p => cycleWitness (oneOutsideGraph types_105_17_g p.left p.right) p.cycle) = true := by
    decide +kernel
  intro p hp
  exact List.all_eq_true.mp check p hp
theorem types_105_17_complete : ∀ s : Finset (Fin 10),
    maskPossible (k := 5) types_105_17_g 17 types_105_17_paths s →
      (potential (k := 5) types_105_17_g s).Nonempty → s ∈ types_105_17_bank := by
  decide +kernel
#print axioms types_105_17_sound
#print axioms types_105_17_complete
end C8Skeleton.ContactMask

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_105_17_table : List DualRow := [⟨6,341,1⟩, ⟨7,341,1⟩, ⟨8,341,1⟩, ⟨9,341,1⟩, ⟨10,853,0⟩, ⟨11,853,0⟩, ⟨12,853,0⟩, ⟨13,853,0⟩, ⟨14,853,0⟩, ⟨15,853,0⟩, ⟨16,853,0⟩, ⟨17,853,0⟩]
theorem types_105_17_table_checked :
    types_105_17_table.all (fun r => DualRow.check (k := 5) types_105_17_g types_105_17_bank r) = true := by
  decide +kernel

theorem types_105_17_table_upper {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 10 ↪ V)
    (amb : ∀ i j : Fin 10, adj types_105_17_g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin 5, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (r : DualRow) (hr : r ∈ types_105_17_table)
    (cap : ∀ v, G.degree v ≤ r.cap) : H.edgeFinset.card ≤ capTarget r.cap := by
  have len : types_105_17_g.length = 10 := by decide +kernel
  have zero : OutsideZero (k := 5) types_105_17_g := by decide +kernel
  exact cap_table_bound (k := 5) types_105_17_g c len amb zero hpair sub strong cover free
    types_105_17_paths types_105_17_sound types_105_17_bank types_105_17_complete r cap
    (List.all_eq_true.mp types_105_17_table_checked r hr)

#print axioms types_105_17_table_checked
#print axioms types_105_17_table_upper
end C8Skeleton.ContactMask

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_248_17_g : Graph := [854, 1, 345, 4, 357, 16, 661, 64, 533, 321]
def types_248_17_paths : List (ContactPath 5) := [⟨0,3,847864842⟩, ⟨0,5,1418289674⟩, ⟨0,7,1989689866⟩, ⟨1,2,680935450⟩, ⟨1,3,847536154⟩, ⟨1,4,1217798170⟩, ⟨1,5,1417830426⟩, ⟨1,6,1770266650⟩, ⟨1,7,1984438298⟩, ⟨1,8,2305040410⟩, ⟨1,9,2554732570⟩, ⟨2,5,1418289194⟩, ⟨2,7,1989689386⟩, ⟨3,4,1217790522⟩, ⟨3,5,1416167994⟩, ⟨3,6,1770259002⟩, ⟨3,7,1984430650⟩, ⟨3,8,2305032762⟩, ⟨3,9,2554724922⟩, ⟨4,7,1989681226⟩, ⟨5,6,1770128474⟩, ⟨5,7,1982334042⟩, ⟨5,8,2304902234⟩, ⟨5,9,2552628314⟩, ⟨7,8,2298750586⟩, ⟨7,9,2554463866⟩]
def types_248_17_bank : List (Finset (Fin 10)) := [{0}, {0,1}, {2}, {0,2}, {2,3}, {4}, {0,4}, {2,4}, {0,2,4}, {4,5}, {6}, {0,6}, {2,6}, {0,2,6}, {4,6}, {0,4,6}, {2,4,6}, {0,2,4,6}, {6,7}, {0,8}, {2,8}, {0,2,8}, {4,8}, {0,4,8}, {2,4,8}, {0,2,4,8}, {6,8}, {0,6,8}, {2,6,8}, {0,2,6,8}, {4,6,8}, {0,4,6,8}, {2,4,6,8}, {0,2,4,6,8}, {0,9}, {2,9}, {0,2,9}, {4,9}, {0,4,9}, {2,4,9}, {0,2,4,9}, {6,9}, {0,6,9}, {2,6,9}, {0,2,6,9}, {4,6,9}, {0,4,6,9}, {2,4,6,9}, {0,2,4,6,9}, {0,8,9}, {2,8,9}, {0,2,8,9}, {4,8,9}, {0,4,8,9}, {2,4,8,9}, {0,2,4,8,9}, {6,8,9}, {0,6,8,9}, {2,6,8,9}, {0,2,6,8,9}, {4,6,8,9}, {0,4,6,8,9}, {2,4,6,8,9}, {0,2,4,6,8,9}]
theorem types_248_17_sound : ∀ p ∈ types_248_17_paths,
    cycleWitness (oneOutsideGraph types_248_17_g p.left p.right) p.cycle = true := by
  have check : types_248_17_paths.all
      (fun p => cycleWitness (oneOutsideGraph types_248_17_g p.left p.right) p.cycle) = true := by
    decide +kernel
  intro p hp
  exact List.all_eq_true.mp check p hp
theorem types_248_17_complete : ∀ s : Finset (Fin 10),
    maskPossible (k := 5) types_248_17_g 17 types_248_17_paths s →
      (potential (k := 5) types_248_17_g s).Nonempty → s ∈ types_248_17_bank := by
  decide +kernel
#print axioms types_248_17_sound
#print axioms types_248_17_complete
end C8Skeleton.ContactMask

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_248_17_table : List DualRow := [⟨6,340,4⟩, ⟨7,341,4⟩, ⟨8,341,4⟩, ⟨9,853,0⟩, ⟨10,853,0⟩, ⟨11,853,0⟩, ⟨12,853,0⟩, ⟨13,853,0⟩, ⟨14,853,0⟩, ⟨15,853,0⟩, ⟨16,853,0⟩, ⟨17,853,0⟩]
theorem types_248_17_table_checked :
    types_248_17_table.all (fun r => DualRow.check (k := 5) types_248_17_g types_248_17_bank r) = true := by
  decide +kernel

theorem types_248_17_table_upper {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 10 ↪ V)
    (amb : ∀ i j : Fin 10, adj types_248_17_g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin 5, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (r : DualRow) (hr : r ∈ types_248_17_table)
    (cap : ∀ v, G.degree v ≤ r.cap) : H.edgeFinset.card ≤ capTarget r.cap := by
  have len : types_248_17_g.length = 10 := by decide +kernel
  have zero : OutsideZero (k := 5) types_248_17_g := by decide +kernel
  exact cap_table_bound (k := 5) types_248_17_g c len amb zero hpair sub strong cover free
    types_248_17_paths types_248_17_sound types_248_17_bank types_248_17_complete r cap
    (List.all_eq_true.mp types_248_17_table_checked r hr)

#print axioms types_248_17_table_checked
#print axioms types_248_17_table_upper
end C8Skeleton.ContactMask

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_258_17_g : Graph := [854, 1, 857, 4, 357, 16, 661, 64, 533, 325]
def types_258_17_paths : List (ContactPath 5) := [⟨0,3,847864842⟩, ⟨0,5,1418289674⟩, ⟨0,7,1989689866⟩, ⟨1,2,680935450⟩, ⟨1,3,848707610⟩, ⟨1,4,1217798170⟩, ⟨1,5,1416175642⟩, ⟨1,6,1770266650⟩, ⟨1,7,1984438298⟩, ⟨1,8,2305040410⟩, ⟨1,9,2554732570⟩, ⟨2,5,1418289194⟩, ⟨2,7,1989689386⟩, ⟨3,4,1217790522⟩, ⟨3,5,1416167994⟩, ⟨3,6,1770259002⟩, ⟨3,7,1984430650⟩, ⟨3,8,2305032762⟩, ⟨3,9,2554724922⟩, ⟨4,7,1989681226⟩, ⟨5,6,1770128474⟩, ⟨5,7,1989280858⟩, ⟨5,8,2304902234⟩, ⟨5,9,2552628314⟩, ⟨7,8,2300839546⟩, ⟨7,9,2554463866⟩]
def types_258_17_bank : List (Finset (Fin 10)) := [{0}, {0,1}, {2}, {0,2}, {2,3}, {4}, {0,4}, {2,4}, {0,2,4}, {4,5}, {6}, {0,6}, {2,6}, {0,2,6}, {4,6}, {0,4,6}, {2,4,6}, {0,2,4,6}, {6,7}, {0,8}, {2,8}, {0,2,8}, {4,8}, {0,4,8}, {2,4,8}, {0,2,4,8}, {6,8}, {0,6,8}, {2,6,8}, {0,2,6,8}, {4,6,8}, {0,4,6,8}, {2,4,6,8}, {0,2,4,6,8}, {0,9}, {2,9}, {0,2,9}, {4,9}, {0,4,9}, {2,4,9}, {0,2,4,9}, {6,9}, {0,6,9}, {2,6,9}, {0,2,6,9}, {4,6,9}, {0,4,6,9}, {2,4,6,9}, {0,2,4,6,9}, {0,8,9}, {2,8,9}, {0,2,8,9}, {4,8,9}, {0,4,8,9}, {2,4,8,9}, {0,2,4,8,9}, {6,8,9}, {0,6,8,9}, {2,6,8,9}, {0,2,6,8,9}, {4,6,8,9}, {0,4,6,8,9}, {2,4,6,8,9}, {0,2,4,6,8,9}]
theorem types_258_17_sound : ∀ p ∈ types_258_17_paths,
    cycleWitness (oneOutsideGraph types_258_17_g p.left p.right) p.cycle = true := by
  have check : types_258_17_paths.all
      (fun p => cycleWitness (oneOutsideGraph types_258_17_g p.left p.right) p.cycle) = true := by
    decide +kernel
  intro p hp
  exact List.all_eq_true.mp check p hp
theorem types_258_17_complete : ∀ s : Finset (Fin 10),
    maskPossible (k := 5) types_258_17_g 17 types_258_17_paths s →
      (potential (k := 5) types_258_17_g s).Nonempty → s ∈ types_258_17_bank := by
  decide +kernel
#print axioms types_258_17_sound
#print axioms types_258_17_complete
end C8Skeleton.ContactMask

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_258_17_table : List DualRow := [⟨6,848,0⟩, ⟨7,341,16⟩, ⟨8,853,0⟩, ⟨9,853,0⟩, ⟨10,853,0⟩, ⟨11,853,0⟩, ⟨12,853,0⟩, ⟨13,853,0⟩, ⟨14,853,0⟩, ⟨15,853,0⟩, ⟨16,853,0⟩, ⟨17,853,0⟩]
theorem types_258_17_table_checked :
    types_258_17_table.all (fun r => DualRow.check (k := 5) types_258_17_g types_258_17_bank r) = true := by
  decide +kernel

theorem types_258_17_table_upper {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 10 ↪ V)
    (amb : ∀ i j : Fin 10, adj types_258_17_g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin 5, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (r : DualRow) (hr : r ∈ types_258_17_table)
    (cap : ∀ v, G.degree v ≤ r.cap) : H.edgeFinset.card ≤ capTarget r.cap := by
  have len : types_258_17_g.length = 10 := by decide +kernel
  have zero : OutsideZero (k := 5) types_258_17_g := by decide +kernel
  exact cap_table_bound (k := 5) types_258_17_g c len amb zero hpair sub strong cover free
    types_258_17_paths types_258_17_sound types_258_17_bank types_258_17_complete r cap
    (List.all_eq_true.mp types_258_17_table_checked r hr)

#print axioms types_258_17_table_checked
#print axioms types_258_17_table_upper
end C8Skeleton.ContactMask

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_295_17_g : Graph := [342, 1, 345, 4, 613, 16, 661, 64, 517, 336]
def types_295_17_paths : List (ContactPath 5) := [⟨0,3,847864842⟩, ⟨0,5,1416200714⟩, ⟨0,7,1984528906⟩, ⟨1,2,680935450⟩, ⟨1,3,845758490⟩, ⟨1,4,1184374810⟩, ⟨1,5,1419124762⟩, ⟨1,6,1687691290⟩, ⟨1,7,1989419034⟩, ⟨1,8,2305040410⟩, ⟨1,9,2552643610⟩, ⟨2,5,1416200234⟩, ⟨2,7,1984528426⟩, ⟨3,4,1184367162⟩, ⟨3,5,1419117114⟩, ⟨3,6,1687683642⟩, ⟨3,7,1989411386⟩, ⟨3,8,2305032762⟩, ⟨3,9,2550547002⟩, ⟨4,7,1989681226⟩, ⟨5,6,1770128474⟩, ⟨5,7,1982334042⟩, ⟨5,8,2304902234⟩, ⟨5,9,2552628314⟩, ⟨7,8,2302805626⟩, ⟨7,9,2552497786⟩]
def types_295_17_bank : List (Finset (Fin 10)) := [{0}, {0,1}, {2}, {0,2}, {2,3}, {4}, {0,4}, {2,4}, {0,2,4}, {4,5}, {6}, {0,6}, {2,6}, {0,2,6}, {4,6}, {0,4,6}, {2,4,6}, {0,2,4,6}, {6,7}, {0,8}, {2,8}, {0,2,8}, {4,8}, {0,4,8}, {2,4,8}, {0,2,4,8}, {6,8}, {0,6,8}, {2,6,8}, {0,2,6,8}, {4,6,8}, {0,4,6,8}, {2,4,6,8}, {0,2,4,6,8}, {0,9}, {2,9}, {0,2,9}, {4,9}, {0,4,9}, {2,4,9}, {0,2,4,9}, {6,9}, {0,6,9}, {2,6,9}, {0,2,6,9}, {4,6,9}, {0,4,6,9}, {2,4,6,9}, {0,2,4,6,9}, {0,8,9}, {2,8,9}, {0,2,8,9}, {4,8,9}, {0,4,8,9}, {2,4,8,9}, {0,2,4,8,9}, {6,8,9}, {0,6,8,9}, {2,6,8,9}, {0,2,6,8,9}, {4,6,8,9}, {0,4,6,8,9}, {2,4,6,8,9}, {0,2,4,6,8,9}]
theorem types_295_17_sound : ∀ p ∈ types_295_17_paths,
    cycleWitness (oneOutsideGraph types_295_17_g p.left p.right) p.cycle = true := by
  have check : types_295_17_paths.all
      (fun p => cycleWitness (oneOutsideGraph types_295_17_g p.left p.right) p.cycle) = true := by
    decide +kernel
  intro p hp
  exact List.all_eq_true.mp check p hp
theorem types_295_17_complete : ∀ s : Finset (Fin 10),
    maskPossible (k := 5) types_295_17_g 17 types_295_17_paths s →
      (potential (k := 5) types_295_17_g s).Nonempty → s ∈ types_295_17_bank := by
  decide +kernel
#print axioms types_295_17_sound
#print axioms types_295_17_complete
end C8Skeleton.ContactMask

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_295_17_table : List DualRow := [⟨6,341,1⟩, ⟨8,341,1⟩, ⟨9,341,1⟩, ⟨10,853,0⟩, ⟨11,853,0⟩, ⟨12,853,0⟩, ⟨13,853,0⟩, ⟨14,853,0⟩, ⟨15,853,0⟩, ⟨16,853,0⟩, ⟨17,853,0⟩]
theorem types_295_17_table_checked :
    types_295_17_table.all (fun r => DualRow.check (k := 5) types_295_17_g types_295_17_bank r) = true := by
  decide +kernel

theorem types_295_17_table_upper {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 10 ↪ V)
    (amb : ∀ i j : Fin 10, adj types_295_17_g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin 5, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (r : DualRow) (hr : r ∈ types_295_17_table)
    (cap : ∀ v, G.degree v ≤ r.cap) : H.edgeFinset.card ≤ capTarget r.cap := by
  have len : types_295_17_g.length = 10 := by decide +kernel
  have zero : OutsideZero (k := 5) types_295_17_g := by decide +kernel
  exact cap_table_bound (k := 5) types_295_17_g c len amb zero hpair sub strong cover free
    types_295_17_paths types_295_17_sound types_295_17_bank types_295_17_complete r cap
    (List.all_eq_true.mp types_295_17_table_checked r hr)

#print axioms types_295_17_table_checked
#print axioms types_295_17_table_upper
end C8Skeleton.ContactMask
