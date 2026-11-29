import C8ExteriorRowStock

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_31_17_g : Graph := [382, 1, 377, 341, 365, 341, 445, 64, 637, 256]
def types_31_17_paths : List (ContactPath 5) := [⟨0,2,677724938⟩, ⟨0,3,946160138⟩, ⟨0,4,1213608458⟩, ⟨0,5,1482961418⟩, ⟨0,6,1750348298⟩, ⟨0,7,1985229322⟩, ⟨0,8,2253664778⟩, ⟨0,9,2555654666⟩, ⟨1,2,643051546⟩, ⟨1,3,911482906⟩, ⟨1,4,1164124186⟩, ⟨1,5,1447239706⟩, ⟨1,6,1698897946⟩, ⟨1,7,1984110618⟩, ⟨1,8,2235768858⟩, ⟨1,9,2554535962⟩, ⟨2,3,946159658⟩, ⟨2,4,1213607978⟩, ⟨2,5,1482960938⟩, ⟨2,6,1750347818⟩, ⟨2,7,1985228842⟩, ⟨2,8,2253664298⟩, ⟨2,9,2555654186⟩, ⟨3,4,1214586938⟩, ⟨3,5,1482956858⟩, ⟨3,6,1750343738⟩, ⟨3,7,1985224762⟩, ⟨3,8,2253660218⟩, ⟨3,9,2555650106⟩, ⟨4,5,1482891338⟩, ⟨4,6,1703092298⟩, ⟨4,7,1988304970⟩, ⟨4,8,2237866058⟩, ⟨4,9,2556633162⟩, ⟨5,6,1749229658⟩, ⟨5,7,1984110682⟩, ⟨5,8,2252546138⟩, ⟨5,9,2554536026⟩, ⟨6,8,2235768938⟩, ⟨6,9,2554536042⟩, ⟨7,8,2217870970⟩, ⟨7,9,2553415290⟩]
def types_31_17_bank : List (Finset (Fin 10)) := [{0}, {0,1}, {2}, {3}, {4}, {5}, {6}, {6,7}, {8}, {8,9}]
theorem types_31_17_sound : ∀ p ∈ types_31_17_paths,
    cycleWitness (oneOutsideGraph types_31_17_g p.left p.right) p.cycle = true := by
  have check : types_31_17_paths.all
      (fun p => cycleWitness (oneOutsideGraph types_31_17_g p.left p.right) p.cycle) = true := by
    decide +kernel
  intro p hp
  exact List.all_eq_true.mp check p hp
theorem types_31_17_complete : ∀ s : Finset (Fin 10),
    maskPossible (k := 5) types_31_17_g 17 types_31_17_paths s →
      (potential (k := 5) types_31_17_g s).Nonempty → s ∈ types_31_17_bank := by
  decide +kernel
#print axioms types_31_17_sound
#print axioms types_31_17_complete
end C8Skeleton.ContactMask

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports Finset
open scoped BigOperators
set_option maxRecDepth 50000
set_option maxHeartbeats 0
local notation "B" => types_31_17_g
local notation "F" => (Fin 10)
def roots31 : Finset F := {0,2,3,4,5,6,8}

theorem row31_ge7_upper {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : F ↪ V)
    (amb : ∀ i j : F, adj B i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin 5, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (Δ : Nat) (low : 7 ≤ Δ) (hi : Δ ≤ 17)
    (cap : ∀ v, G.degree v ≤ Δ) : H.edgeFinset.card ≤ 7*Δ-21 := by
  have len : (B).length = 10 := by decide +kernel
  have zero : OutsideZero (k := 5) B := by decide +kernel
  have high : ∀ i : F, adj B i.val 10 = false ∧ adj B i.val 11 = false := by
    decide +kernel
  have actual (i : F) (x : V) (off : ∀ j, x ≠ c j) (spoke : H.Adj (c i) x) :
      contacts (k := 5) G c x ∈ types_31_17_bank ∧ i ∈ potential (k := 5) B (contacts (k := 5) G c x) := by
    have h : i ∈ contacts (k := 5) H c x := (mem_contacts (k := 5) c x i).2 spoke
    exact ⟨actual_mask_in_bank (k := 5) B c x off len amb zero hpair sub strong free
      17 (fun v => (cap v).trans hi) types_31_17_paths types_31_17_sound types_31_17_bank types_31_17_complete ⟨i,h⟩,
      actual_subset_potential (k := 5) B c x off amb hpair sub strong h⟩
  have allowed (i : F) (x : V) (off : ∀ j, x ≠ c j) (spoke : H.Adj (c i) x) :
      i ∈ roots31 := by
    have chk : types_31_17_bank.all (fun s => decide (∀ i : F, i ∈ potential (k := 5) B s → i ∈ roots31)) = true := by
      decide +kernel
    obtain ⟨ha, hb⟩ := actual i x off spoke
    exact (of_decide_eq_true (List.all_eq_true.mp chk _ ha)) i hb
  have noCross (a b : F)
      (chk : types_31_17_bank.all (fun s =>
        decide (a ∈ potential (k := 5) B s → b ∉ s)) = true)
      (x : V) (off : ∀ j, x ≠ c j) (spoke : H.Adj (c a) x) : ¬ G.Adj (c b) x := by
    intro h
    obtain ⟨ha,hb⟩ := actual a x off spoke
    exact (of_decide_eq_true (List.all_eq_true.mp chk _ ha)) hb ((mem_contacts (k := 5) c x b).2 h)

  have cut0 := singleton_contact_cut (k := 5) len high c amb sub strong free 3 5
    (by decide +kernel) (by decide +kernel)
    (fun x off hs hx => noCross 3 5 (by decide +kernel) x off hs hx.symm)
    (noCross 5 3 (by decide +kernel))
    2874556931 (by decide +kernel)
  rcases cut0 with empty0 | empty0
  ·
    refine bound_from_allowed_roots (k := 5) B c amb hpair sub strong cover
      Δ (7*Δ-21) cap (Finset.erase roots31 3) ?_ ?_
    · intro i x off edge
      have hi0 := allowed i x off edge
      exact Finset.mem_erase.mpr ⟨(fun eq => by subst i; exact empty0 x off edge), hi0⟩
    · interval_cases Δ <;> decide +kernel
  ·
    refine bound_from_allowed_roots (k := 5) B c amb hpair sub strong cover
      Δ (7*Δ-21) cap (Finset.erase roots31 5) ?_ ?_
    · intro i x off edge
      have hi0 := allowed i x off edge
      exact Finset.mem_erase.mpr ⟨(fun eq => by subst i; exact empty0 x off edge), hi0⟩
    · interval_cases Δ <;> decide +kernel
#print axioms row31_ge7_upper
end C8Skeleton.ContactMask

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_54_17_g : Graph := [382, 1, 345, 357, 357, 345, 445, 64, 637, 256]
def types_54_17_paths : List (ContactPath 5) := [⟨0,2,677663498⟩, ⟨0,3,946160138⟩, ⟨0,4,1214591498⟩, ⟨0,5,1480995338⟩, ⟨0,6,1749365258⟩, ⟨0,7,1984246282⟩, ⟨0,8,2252681738⟩, ⟨0,9,2554671626⟩, ⟨1,2,642068506⟩, ⟨1,3,911482906⟩, ⟨1,4,1179852826⟩, ⟨1,5,1415782426⟩, ⟨1,6,1683169306⟩, ⟨1,7,1985159194⟩, ⟨1,8,2220040218⟩, ⟨1,9,2555584538⟩, ⟨2,3,946159658⟩, ⟨2,4,1214591018⟩, ⟨2,5,1480994858⟩, ⟨2,6,1749364778⟩, ⟨2,7,1984245802⟩, ⟨2,8,2252681258⟩, ⟨2,9,2554671146⟩, ⟨3,4,1213603898⟩, ⟨3,5,1482956858⟩, ⟨3,6,1750343738⟩, ⟨3,7,1985224762⟩, ⟨3,8,2253660218⟩, ⟨3,9,2555650106⟩, ⟨4,5,1482891338⟩, ⟨4,6,1750278218⟩, ⟨4,7,1985159242⟩, ⟨4,8,2253594698⟩, ⟨4,9,2555584586⟩, ⟨5,6,1686315098⟩, ⟨5,7,1988304986⟩, ⟨5,8,2221088858⟩, ⟨5,9,2556633178⟩, ⟨6,8,2220040298⟩, ⟨6,9,2555584618⟩, ⟨7,8,2234648186⟩, ⟨7,9,2553415290⟩]
def types_54_17_bank : List (Finset (Fin 10)) := [{0}, {0,1}, {2}, {3}, {4}, {5}, {6}, {6,7}, {8}, {8,9}]
theorem types_54_17_sound : ∀ p ∈ types_54_17_paths,
    cycleWitness (oneOutsideGraph types_54_17_g p.left p.right) p.cycle = true := by
  have check : types_54_17_paths.all
      (fun p => cycleWitness (oneOutsideGraph types_54_17_g p.left p.right) p.cycle) = true := by
    decide +kernel
  intro p hp
  exact List.all_eq_true.mp check p hp
theorem types_54_17_complete : ∀ s : Finset (Fin 10),
    maskPossible (k := 5) types_54_17_g 17 types_54_17_paths s →
      (potential (k := 5) types_54_17_g s).Nonempty → s ∈ types_54_17_bank := by
  decide +kernel
#print axioms types_54_17_sound
#print axioms types_54_17_complete
end C8Skeleton.ContactMask

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports Finset
open scoped BigOperators
set_option maxRecDepth 50000
set_option maxHeartbeats 0
local notation "B" => types_54_17_g
local notation "F" => (Fin 10)
def roots54 : Finset F := {0,2,3,4,5,6,8}

theorem row54_ge7_upper {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : F ↪ V)
    (amb : ∀ i j : F, adj B i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin 5, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (Δ : Nat) (low : 7 ≤ Δ) (hi : Δ ≤ 17)
    (cap : ∀ v, G.degree v ≤ Δ) : H.edgeFinset.card ≤ 7*Δ-21 := by
  have len : (B).length = 10 := by decide +kernel
  have zero : OutsideZero (k := 5) B := by decide +kernel
  have high : ∀ i : F, adj B i.val 10 = false ∧ adj B i.val 11 = false := by
    decide +kernel
  have actual (i : F) (x : V) (off : ∀ j, x ≠ c j) (spoke : H.Adj (c i) x) :
      contacts (k := 5) G c x ∈ types_54_17_bank ∧ i ∈ potential (k := 5) B (contacts (k := 5) G c x) := by
    have h : i ∈ contacts (k := 5) H c x := (mem_contacts (k := 5) c x i).2 spoke
    exact ⟨actual_mask_in_bank (k := 5) B c x off len amb zero hpair sub strong free
      17 (fun v => (cap v).trans hi) types_54_17_paths types_54_17_sound types_54_17_bank types_54_17_complete ⟨i,h⟩,
      actual_subset_potential (k := 5) B c x off amb hpair sub strong h⟩
  have allowed (i : F) (x : V) (off : ∀ j, x ≠ c j) (spoke : H.Adj (c i) x) :
      i ∈ roots54 := by
    have chk : types_54_17_bank.all (fun s => decide (∀ i : F, i ∈ potential (k := 5) B s → i ∈ roots54)) = true := by
      decide +kernel
    obtain ⟨ha, hb⟩ := actual i x off spoke
    exact (of_decide_eq_true (List.all_eq_true.mp chk _ ha)) i hb
  have noCross (a b : F)
      (chk : types_54_17_bank.all (fun s =>
        decide (a ∈ potential (k := 5) B s → b ∉ s)) = true)
      (x : V) (off : ∀ j, x ≠ c j) (spoke : H.Adj (c a) x) : ¬ G.Adj (c b) x := by
    intro h
    obtain ⟨ha,hb⟩ := actual a x off spoke
    exact (of_decide_eq_true (List.all_eq_true.mp chk _ ha)) hb ((mem_contacts (k := 5) c x b).2 h)

  have cut0 := singleton_contact_cut (k := 5) len high c amb sub strong free 2 5
    (by decide +kernel) (by decide +kernel)
    (fun x off hs hx => noCross 2 5 (by decide +kernel) x off hs hx.symm)
    (noCross 5 2 (by decide +kernel))
    2874434306 (by decide +kernel)
  have cut1 := singleton_contact_cut (k := 5) len high c amb sub strong free 3 4
    (by decide +kernel) (by decide +kernel)
    (fun x off hs hx => noCross 3 4 (by decide +kernel) x off hs hx.symm)
    (noCross 4 3 (by decide +kernel))
    2873451011 (by decide +kernel)
  rcases cut0 with empty0 | empty0
  ·
    rcases cut1 with empty1 | empty1
    ·
      refine bound_from_allowed_roots (k := 5) B c amb hpair sub strong cover
        Δ (7*Δ-21) cap (Finset.erase (Finset.erase roots54 2) 3) ?_ ?_
      · intro i x off edge
        have hi0 := allowed i x off edge
        exact Finset.mem_erase.mpr ⟨(fun eq => by subst i; exact empty1 x off edge), Finset.mem_erase.mpr ⟨(fun eq => by subst i; exact empty0 x off edge), hi0⟩⟩
      · interval_cases Δ <;> decide +kernel
    ·
      refine bound_from_allowed_roots (k := 5) B c amb hpair sub strong cover
        Δ (7*Δ-21) cap (Finset.erase (Finset.erase roots54 2) 4) ?_ ?_
      · intro i x off edge
        have hi0 := allowed i x off edge
        exact Finset.mem_erase.mpr ⟨(fun eq => by subst i; exact empty1 x off edge), Finset.mem_erase.mpr ⟨(fun eq => by subst i; exact empty0 x off edge), hi0⟩⟩
      · interval_cases Δ <;> decide +kernel
  ·
    rcases cut1 with empty1 | empty1
    ·
      refine bound_from_allowed_roots (k := 5) B c amb hpair sub strong cover
        Δ (7*Δ-21) cap (Finset.erase (Finset.erase roots54 5) 3) ?_ ?_
      · intro i x off edge
        have hi0 := allowed i x off edge
        exact Finset.mem_erase.mpr ⟨(fun eq => by subst i; exact empty1 x off edge), Finset.mem_erase.mpr ⟨(fun eq => by subst i; exact empty0 x off edge), hi0⟩⟩
      · interval_cases Δ <;> decide +kernel
    ·
      refine bound_from_allowed_roots (k := 5) B c amb hpair sub strong cover
        Δ (7*Δ-21) cap (Finset.erase (Finset.erase roots54 5) 4) ?_ ?_
      · intro i x off edge
        have hi0 := allowed i x off edge
        exact Finset.mem_erase.mpr ⟨(fun eq => by subst i; exact empty1 x off edge), Finset.mem_erase.mpr ⟨(fun eq => by subst i; exact empty0 x off edge), hi0⟩⟩
      · interval_cases Δ <;> decide +kernel
#print axioms row54_ge7_upper
end C8Skeleton.ContactMask
