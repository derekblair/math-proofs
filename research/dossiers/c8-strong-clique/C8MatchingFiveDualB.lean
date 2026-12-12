import C8ContactDualTable

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_464_17_g : Graph := [342, 1, 169, 516, 161, 276, 129, 340, 673, 264]
def types_464_17_paths : List (ContactPath 5) := [⟨0,2,597185546⟩, ⟨0,3,846746634⟩, ⟨0,4,1166619146⟩, ⟨0,6,1737044490⟩, ⟨0,8,2301776906⟩, ⟨0,9,2557760010⟩, ⟨1,2,663044122⟩, ⟨1,3,965025818⟩, ⟨1,4,1199906842⟩, ⟨1,5,1486037018⟩, ⟨1,6,1732583450⟩, ⟨1,7,2022907930⟩, ⟨1,8,2269454362⟩, ⟨1,9,2468691994⟩, ⟨2,3,965034026⟩, ⟨2,4,1166499882⟩, ⟨2,5,1409848106⟩, ⟨2,6,1736785962⟩, ⟨2,7,1946719018⟩, ⟨2,8,2236047402⟩, ⟨3,4,1159760186⟩, ⟨3,5,1483997754⟩, ⟨3,6,1730185530⟩, ⟨3,7,2018771514⟩, ⟨3,9,2555642426⟩, ⟨4,5,1486037066⟩, ⟨4,6,1736777802⟩, ⟨4,7,2022907978⟩, ⟨4,8,2233950282⟩, ⟨4,9,2468831306⟩, ⟨5,6,1619604058⟩, ⟨5,8,2301756506⟩, ⟨5,9,2557739610⟩, ⟨6,7,2022908010⟩, ⟨6,8,2269454442⟩, ⟨6,9,2468692074⟩, ⟨7,8,2301756538⟩, ⟨7,9,2555642490⟩, ⟨8,9,2468692106⟩]
def types_464_17_bank : List (Finset (Fin 10)) := [{0}, {0,1}, {0,5}, {0,7}, {0,5,7}, {3,8}, {2,9}]
theorem types_464_17_sound : ∀ p ∈ types_464_17_paths,
    cycleWitness (oneOutsideGraph types_464_17_g p.left p.right) p.cycle = true := by
  have check : types_464_17_paths.all
      (fun p => cycleWitness (oneOutsideGraph types_464_17_g p.left p.right) p.cycle) = true := by
    decide +kernel
  intro p hp
  exact List.all_eq_true.mp check p hp
theorem types_464_17_complete : ∀ s : Finset (Fin 10),
    maskPossible (k := 5) types_464_17_g 17 types_464_17_paths s →
      (potential (k := 5) types_464_17_g s).Nonempty → s ∈ types_464_17_bank := by
  decide +kernel
#print axioms types_464_17_sound
#print axioms types_464_17_complete
end C8Skeleton.ContactMask

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_464_17_table : List DualRow := [⟨6,293,1⟩, ⟨7,293,1⟩, ⟨8,421,0⟩, ⟨9,421,0⟩, ⟨10,421,0⟩, ⟨11,421,0⟩, ⟨12,421,0⟩, ⟨13,421,0⟩, ⟨14,421,0⟩, ⟨15,421,0⟩, ⟨16,421,0⟩, ⟨17,421,0⟩]
theorem types_464_17_table_checked :
    types_464_17_table.all (fun r => DualRow.check (k := 5) types_464_17_g types_464_17_bank r) = true := by
  decide +kernel

theorem types_464_17_table_upper {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 10 ↪ V)
    (amb : ∀ i j : Fin 10, adj types_464_17_g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin 5, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (r : DualRow) (hr : r ∈ types_464_17_table)
    (cap : ∀ v, G.degree v ≤ r.cap) : H.edgeFinset.card ≤ capTarget r.cap := by
  have len : types_464_17_g.length = 10 := by decide +kernel
  have zero : OutsideZero (k := 5) types_464_17_g := by decide +kernel
  exact cap_table_bound (k := 5) types_464_17_g c len amb zero hpair sub strong cover free
    types_464_17_paths types_464_17_sound types_464_17_bank types_464_17_complete r cap
    (List.all_eq_true.mp types_464_17_table_checked r hr)

#print axioms types_464_17_table_checked
#print axioms types_464_17_table_upper
end C8Skeleton.ContactMask

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_466_17_g : Graph := [342, 161, 169, 516, 161, 278, 129, 342, 673, 264]
def types_466_17_paths : List (ContactPath 5) := [⟨0,1,361312778⟩, ⟨0,2,597184778⟩, ⟨0,3,846483722⟩, ⟨0,4,1166619146⟩, ⟨0,6,1737044490⟩, ⟨0,8,2301776138⟩, ⟨0,9,2557628682⟩, ⟨1,2,663044122⟩, ⟨1,3,965025818⟩, ⟨1,4,1199906842⟩, ⟨1,5,1486037018⟩, ⟨1,6,1732583450⟩, ⟨1,7,2022907930⟩, ⟨1,8,2269454362⟩, ⟨1,9,2468691994⟩, ⟨2,3,965021738⟩, ⟨2,4,1199902762⟩, ⟨2,5,1359516458⟩, ⟨2,6,1732579370⟩, ⟨2,7,1896387370⟩, ⟨2,8,2269450282⟩, ⟨3,4,1158711610⟩, ⟨3,5,1416692282⟩, ⟨3,6,1729136954⟩, ⟨3,7,1951466042⟩, ⟨3,9,2555445818⟩, ⟨4,5,1486037066⟩, ⟨4,6,1730482250⟩, ⟨4,7,2022907978⟩, ⟨4,8,2267353162⟩, ⟨4,9,2468679754⟩, ⟨5,6,1619604058⟩, ⟨5,8,2301755738⟩, ⟨5,9,2557608282⟩, ⟨6,7,2022908010⟩, ⟨6,8,2267353194⟩, ⟨6,9,2468679786⟩, ⟨7,8,2301755770⟩, ⟨7,9,2555511162⟩, ⟨8,9,2468679818⟩]
def types_466_17_bank : List (Finset (Fin 10)) := [{0}, {0,5}, {7}, {0,7}, {5,7}, {0,5,7}, {3,8}, {2,9}]
theorem types_466_17_sound : ∀ p ∈ types_466_17_paths,
    cycleWitness (oneOutsideGraph types_466_17_g p.left p.right) p.cycle = true := by
  have check : types_466_17_paths.all
      (fun p => cycleWitness (oneOutsideGraph types_466_17_g p.left p.right) p.cycle) = true := by
    decide +kernel
  intro p hp
  exact List.all_eq_true.mp check p hp
theorem types_466_17_complete : ∀ s : Finset (Fin 10),
    maskPossible (k := 5) types_466_17_g 17 types_466_17_paths s →
      (potential (k := 5) types_466_17_g s).Nonempty → s ∈ types_466_17_bank := by
  decide +kernel
#print axioms types_466_17_sound
#print axioms types_466_17_complete
end C8Skeleton.ContactMask

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_466_17_table : List DualRow := [⟨6,389,128⟩, ⟨7,389,128⟩, ⟨8,421,0⟩, ⟨9,421,0⟩, ⟨10,421,0⟩, ⟨11,421,0⟩, ⟨12,421,0⟩, ⟨13,421,0⟩, ⟨14,421,0⟩, ⟨15,421,0⟩, ⟨16,421,0⟩, ⟨17,421,0⟩]
theorem types_466_17_table_checked :
    types_466_17_table.all (fun r => DualRow.check (k := 5) types_466_17_g types_466_17_bank r) = true := by
  decide +kernel

theorem types_466_17_table_upper {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 10 ↪ V)
    (amb : ∀ i j : Fin 10, adj types_466_17_g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin 5, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (r : DualRow) (hr : r ∈ types_466_17_table)
    (cap : ∀ v, G.degree v ≤ r.cap) : H.edgeFinset.card ≤ capTarget r.cap := by
  have len : types_466_17_g.length = 10 := by decide +kernel
  have zero : OutsideZero (k := 5) types_466_17_g := by decide +kernel
  exact cap_table_bound (k := 5) types_466_17_g c len amb zero hpair sub strong cover free
    types_466_17_paths types_466_17_sound types_466_17_bank types_466_17_complete r cap
    (List.all_eq_true.mp types_466_17_table_checked r hr)

#print axioms types_466_17_table_checked
#print axioms types_466_17_table_upper
end C8Skeleton.ContactMask

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_467_17_g : Graph := [342, 161, 169, 516, 161, 342, 161, 342, 673, 264]
def types_467_17_paths : List (ContactPath 5) := [⟨0,1,361312778⟩, ⟨0,2,597184778⟩, ⟨0,3,846483722⟩, ⟨0,4,1166619146⟩, ⟨0,6,1703490058⟩, ⟨0,8,2301776138⟩, ⟨0,9,2557628682⟩, ⟨1,2,660946970⟩, ⟨1,3,965025818⟩, ⟨1,4,1197809690⟩, ⟨1,5,1486037018⟩, ⟨1,6,1732583450⟩, ⟨1,7,2022907930⟩, ⟨1,8,2269454362⟩, ⟨1,9,2468691994⟩, ⟨2,3,965021738⟩, ⟨2,4,1197805610⟩, ⟨2,5,1359516458⟩, ⟨2,6,1732579370⟩, ⟨2,7,1896387370⟩, ⟨2,8,2269450282⟩, ⟨3,4,1158711610⟩, ⟨3,5,1416692282⟩, ⟨3,6,1695582522⟩, ⟨3,7,1951466042⟩, ⟨3,9,2555445818⟩, ⟨4,5,1486037066⟩, ⟨4,6,1730482250⟩, ⟨4,7,2022907978⟩, ⟨4,8,2267353162⟩, ⟨4,9,2468679754⟩, ⟨5,6,1619604058⟩, ⟨5,8,2301755738⟩, ⟨5,9,2557608282⟩, ⟨6,7,2022908010⟩, ⟨6,8,2267353194⟩, ⟨6,9,2468679786⟩, ⟨7,8,2301755770⟩, ⟨7,9,2555511162⟩, ⟨8,9,2468679818⟩]
def types_467_17_bank : List (Finset (Fin 10)) := [{0}, {5}, {0,5}, {7}, {0,7}, {5,7}, {0,5,7}, {3,8}, {2,9}]
theorem types_467_17_sound : ∀ p ∈ types_467_17_paths,
    cycleWitness (oneOutsideGraph types_467_17_g p.left p.right) p.cycle = true := by
  have check : types_467_17_paths.all
      (fun p => cycleWitness (oneOutsideGraph types_467_17_g p.left p.right) p.cycle) = true := by
    decide +kernel
  intro p hp
  exact List.all_eq_true.mp check p hp
theorem types_467_17_complete : ∀ s : Finset (Fin 10),
    maskPossible (k := 5) types_467_17_g 17 types_467_17_paths s →
      (potential (k := 5) types_467_17_g s).Nonempty → s ∈ types_467_17_bank := by
  decide +kernel
#print axioms types_467_17_sound
#print axioms types_467_17_complete
end C8Skeleton.ContactMask

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_467_17_table : List DualRow := [⟨8,421,0⟩, ⟨9,421,0⟩, ⟨10,421,0⟩, ⟨11,421,0⟩, ⟨12,421,0⟩, ⟨13,421,0⟩, ⟨14,421,0⟩, ⟨15,421,0⟩, ⟨16,421,0⟩, ⟨17,421,0⟩]
theorem types_467_17_table_checked :
    types_467_17_table.all (fun r => DualRow.check (k := 5) types_467_17_g types_467_17_bank r) = true := by
  decide +kernel

theorem types_467_17_table_upper {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 10 ↪ V)
    (amb : ∀ i j : Fin 10, adj types_467_17_g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin 5, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (r : DualRow) (hr : r ∈ types_467_17_table)
    (cap : ∀ v, G.degree v ≤ r.cap) : H.edgeFinset.card ≤ capTarget r.cap := by
  have len : types_467_17_g.length = 10 := by decide +kernel
  have zero : OutsideZero (k := 5) types_467_17_g := by decide +kernel
  exact cap_table_bound (k := 5) types_467_17_g c len amb zero hpair sub strong cover free
    types_467_17_paths types_467_17_sound types_467_17_bank types_467_17_complete r cap
    (List.all_eq_true.mp types_467_17_table_checked r hr)

#print axioms types_467_17_table_checked
#print axioms types_467_17_table_upper
end C8Skeleton.ContactMask

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_468_17_g : Graph := [342, 129, 169, 516, 161, 276, 129, 342, 673, 264]
def types_468_17_paths : List (ContactPath 5) := [⟨0,1,394867210⟩, ⟨0,2,597192970⟩, ⟨0,3,844394762⟩, ⟨0,4,1166619146⟩, ⟨0,6,1737044490⟩, ⟨0,8,2301784330⟩, ⟨0,9,2555539722⟩, ⟨1,2,663044122⟩, ⟨1,3,965025818⟩, ⟨1,4,1199906842⟩, ⟨1,5,1486037018⟩, ⟨1,6,1732583450⟩, ⟨1,7,2022907930⟩, ⟨1,8,2269454362⟩, ⟨1,9,2468691994⟩, ⟨2,3,965152810⟩, ⟨2,4,1166479402⟩, ⟨2,5,1409848106⟩, ⟨2,6,1736785962⟩, ⟨2,7,1896387370⟩, ⟨2,8,2236026922⟩, ⟨3,4,1192266042⟩, ⟨3,5,1416692282⟩, ⟨3,6,1729136954⟩, ⟨3,7,2018771514⟩, ⟨3,9,2557542970⟩, ⟨4,5,1486037066⟩, ⟨4,6,1736777802⟩, ⟨4,7,2022907978⟩, ⟨4,8,2233929802⟩, ⟨4,9,2468810826⟩, ⟨5,6,1619604058⟩, ⟨5,8,2301756506⟩, ⟨5,9,2557543002⟩, ⟨6,7,2022908010⟩, ⟨6,8,2233929834⟩, ⟨6,9,2468810858⟩, ⟨7,8,2301755770⟩, ⟨7,9,2555511162⟩, ⟨8,9,2468810890⟩]
def types_468_17_bank : List (Finset (Fin 10)) := [{0}, {0,5}, {7}, {0,7}, {5,7}, {0,5,7}, {3,8}, {2,9}]
theorem types_468_17_sound : ∀ p ∈ types_468_17_paths,
    cycleWitness (oneOutsideGraph types_468_17_g p.left p.right) p.cycle = true := by
  have check : types_468_17_paths.all
      (fun p => cycleWitness (oneOutsideGraph types_468_17_g p.left p.right) p.cycle) = true := by
    decide +kernel
  intro p hp
  exact List.all_eq_true.mp check p hp
theorem types_468_17_complete : ∀ s : Finset (Fin 10),
    maskPossible (k := 5) types_468_17_g 17 types_468_17_paths s →
      (potential (k := 5) types_468_17_g s).Nonempty → s ∈ types_468_17_bank := by
  decide +kernel
#print axioms types_468_17_sound
#print axioms types_468_17_complete
end C8Skeleton.ContactMask

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_468_17_table : List DualRow := [⟨6,389,1⟩, ⟨7,389,1⟩, ⟨8,421,0⟩, ⟨9,421,0⟩, ⟨10,421,0⟩, ⟨11,421,0⟩, ⟨12,421,0⟩, ⟨13,421,0⟩, ⟨14,421,0⟩, ⟨15,421,0⟩, ⟨16,421,0⟩, ⟨17,421,0⟩]
theorem types_468_17_table_checked :
    types_468_17_table.all (fun r => DualRow.check (k := 5) types_468_17_g types_468_17_bank r) = true := by
  decide +kernel

theorem types_468_17_table_upper {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 10 ↪ V)
    (amb : ∀ i j : Fin 10, adj types_468_17_g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin 5, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (r : DualRow) (hr : r ∈ types_468_17_table)
    (cap : ∀ v, G.degree v ≤ r.cap) : H.edgeFinset.card ≤ capTarget r.cap := by
  have len : types_468_17_g.length = 10 := by decide +kernel
  have zero : OutsideZero (k := 5) types_468_17_g := by decide +kernel
  exact cap_table_bound (k := 5) types_468_17_g c len amb zero hpair sub strong cover free
    types_468_17_paths types_468_17_sound types_468_17_bank types_468_17_complete r cap
    (List.all_eq_true.mp types_468_17_table_checked r hr)

#print axioms types_468_17_table_checked
#print axioms types_468_17_table_upper
end C8Skeleton.ContactMask

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_469_17_g : Graph := [342, 1, 169, 516, 161, 340, 161, 340, 673, 264]
def types_469_17_paths : List (ContactPath 5) := [⟨0,2,597185546⟩, ⟨0,3,846615562⟩, ⟨0,4,1166619146⟩, ⟨0,6,1703490058⟩, ⟨0,8,2301776906⟩, ⟨0,9,2557760010⟩, ⟨1,2,660946970⟩, ⟨1,3,965025818⟩, ⟨1,4,1197809690⟩, ⟨1,5,1486037018⟩, ⟨1,6,1732583450⟩, ⟨1,7,2022907930⟩, ⟨1,8,2269454362⟩, ⟨1,9,2468691994⟩, ⟨2,3,965034026⟩, ⟨2,4,1199923242⟩, ⟨2,5,1409848106⟩, ⟨2,6,1736785962⟩, ⟨2,7,1946719018⟩, ⟨2,8,2271559722⟩, ⟨3,4,1159760186⟩, ⟨3,5,1450443322⟩, ⟨3,6,1696631098⟩, ⟨3,7,1985217082⟩, ⟨3,9,2555642426⟩, ⟨4,5,1486037066⟩, ⟨4,6,1736777802⟩, ⟨4,7,2022907978⟩, ⟨4,8,2271551562⟩, ⟨4,9,2468700234⟩, ⟨5,6,1619604058⟩, ⟨5,8,2301756506⟩, ⟨5,9,2557739610⟩, ⟨6,7,2022908010⟩, ⟨6,8,2269454442⟩, ⟨6,9,2468692074⟩, ⟨7,8,2301756538⟩, ⟨7,9,2555642490⟩, ⟨8,9,2468692106⟩]
def types_469_17_bank : List (Finset (Fin 10)) := [{0}, {0,1}, {0,5}, {0,7}, {0,5,7}, {3,8}, {2,9}]
theorem types_469_17_sound : ∀ p ∈ types_469_17_paths,
    cycleWitness (oneOutsideGraph types_469_17_g p.left p.right) p.cycle = true := by
  have check : types_469_17_paths.all
      (fun p => cycleWitness (oneOutsideGraph types_469_17_g p.left p.right) p.cycle) = true := by
    decide +kernel
  intro p hp
  exact List.all_eq_true.mp check p hp
theorem types_469_17_complete : ∀ s : Finset (Fin 10),
    maskPossible (k := 5) types_469_17_g 17 types_469_17_paths s →
      (potential (k := 5) types_469_17_g s).Nonempty → s ∈ types_469_17_bank := by
  decide +kernel
#print axioms types_469_17_sound
#print axioms types_469_17_complete
end C8Skeleton.ContactMask

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_469_17_table : List DualRow := [⟨6,293,1⟩, ⟨7,293,1⟩, ⟨8,421,0⟩, ⟨9,421,0⟩, ⟨10,421,0⟩, ⟨11,421,0⟩, ⟨12,421,0⟩, ⟨13,421,0⟩, ⟨14,421,0⟩, ⟨15,421,0⟩, ⟨16,421,0⟩, ⟨17,421,0⟩]
theorem types_469_17_table_checked :
    types_469_17_table.all (fun r => DualRow.check (k := 5) types_469_17_g types_469_17_bank r) = true := by
  decide +kernel

theorem types_469_17_table_upper {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin 10 ↪ V)
    (amb : ∀ i j : Fin 10, adj types_469_17_g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin 5, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (r : DualRow) (hr : r ∈ types_469_17_table)
    (cap : ∀ v, G.degree v ≤ r.cap) : H.edgeFinset.card ≤ capTarget r.cap := by
  have len : types_469_17_g.length = 10 := by decide +kernel
  have zero : OutsideZero (k := 5) types_469_17_g := by decide +kernel
  exact cap_table_bound (k := 5) types_469_17_g c len amb zero hpair sub strong cover free
    types_469_17_paths types_469_17_sound types_469_17_bank types_469_17_complete r cap
    (List.all_eq_true.mp types_469_17_table_checked r hr)

#print axioms types_469_17_table_checked
#print axioms types_469_17_table_upper
end C8Skeleton.ContactMask
