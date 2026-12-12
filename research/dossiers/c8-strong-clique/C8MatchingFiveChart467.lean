import C8ContactDualTable
import C8OneShortRow
import C8MatchingFiveGeometry

namespace C8Skeleton.ContactMask
open C8Skeleton.Ports
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def types_467_7_g : Graph := [342, 161, 169, 516, 161, 342, 161, 342, 673, 264]
def types_467_7_paths : List (ContactPath 5) := [⟨0,1,361312778⟩, ⟨0,2,597184778⟩, ⟨0,3,846483722⟩, ⟨0,4,1166619146⟩, ⟨0,6,1703490058⟩, ⟨0,8,2301776138⟩, ⟨0,9,2557628682⟩, ⟨1,2,660946970⟩, ⟨1,3,965025818⟩, ⟨1,4,1197809690⟩, ⟨1,5,1486037018⟩, ⟨1,6,1732583450⟩, ⟨1,7,2022907930⟩, ⟨1,8,2269454362⟩, ⟨1,9,2468691994⟩, ⟨2,3,965021738⟩, ⟨2,4,1197805610⟩, ⟨2,5,1359516458⟩, ⟨2,6,1732579370⟩, ⟨2,7,1896387370⟩, ⟨2,8,2269450282⟩, ⟨3,4,1158711610⟩, ⟨3,5,1416692282⟩, ⟨3,6,1695582522⟩, ⟨3,7,1951466042⟩, ⟨3,9,2555445818⟩, ⟨4,5,1486037066⟩, ⟨4,6,1730482250⟩, ⟨4,7,2022907978⟩, ⟨4,8,2267353162⟩, ⟨4,9,2468679754⟩, ⟨5,6,1619604058⟩, ⟨5,8,2301755738⟩, ⟨5,9,2557608282⟩, ⟨6,7,2022908010⟩, ⟨6,8,2267353194⟩, ⟨6,9,2468679786⟩, ⟨7,8,2301755770⟩, ⟨7,9,2555511162⟩, ⟨8,9,2468679818⟩]
def types_467_7_bank : List (Finset (Fin 10)) := [{0}, {5}, {0,5}, {7}, {0,7}, {5,7}, {0,5,7}, {3,8}, {2,9}]
theorem types_467_7_sound : ∀ p ∈ types_467_7_paths,
    cycleWitness (oneOutsideGraph types_467_7_g p.left p.right) p.cycle = true := by
  have check : types_467_7_paths.all
      (fun p => cycleWitness (oneOutsideGraph types_467_7_g p.left p.right) p.cycle) = true := by
    decide +kernel
  intro p hp
  exact List.all_eq_true.mp check p hp
theorem types_467_7_complete : ∀ s : Finset (Fin 10),
    maskPossible (k := 5) types_467_7_g 7 types_467_7_paths s →
      (potential (k := 5) types_467_7_g s).Nonempty → s ∈ types_467_7_bank := by
  decide +kernel
#print axioms types_467_7_sound
#print axioms types_467_7_complete
end C8Skeleton.ContactMask
namespace C8Skeleton.ContactMask
open C8Skeleton.Ports Finset
open scoped BigOperators
set_option maxRecDepth 50000
set_option maxHeartbeats 0
local notation "B" => types_467_7_g
local notation "F" => (Fin 10)
def roots467 : Finset F := {0,2,5,7,8}

theorem row467_low_upper {V : Type*} [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : F ↪ V)
    (amb : ∀ i j : F, adj B i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin 5, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (free : ¬ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8)
    (Δ : Nat) (low : 6 ≤ Δ) (hi : Δ ≤ 7)
    (cap : ∀ v, G.degree v ≤ Δ) : H.edgeFinset.card ≤ capTarget Δ := by
  classical
  letI : Fintype (C8ActualIncidence.Exterior c) := Fintype.ofFinite _
  have len : (B).length = 10 := by decide +kernel
  have zero : OutsideZero (k := 5) B := by decide +kernel
  have actual (i : F) (x : V) (off : ∀ j, x ≠ c j) (spoke : H.Adj (c i) x) :
      contacts (k := 5) G c x ∈ types_467_7_bank ∧
        i ∈ potential (k := 5) B (contacts (k := 5) G c x) := by
    have h : i ∈ contacts (k := 5) H c x := (mem_contacts (k := 5) c x i).2 spoke
    exact ⟨actual_mask_in_bank (k := 5) B c x off len amb zero hpair sub strong free
      7 (fun v => (cap v).trans hi) types_467_7_paths types_467_7_sound types_467_7_bank
      types_467_7_complete ⟨i,h⟩, actual_subset_potential (k := 5) B c x off amb hpair sub strong h⟩
  have allowed (i : F) (x : V) (off : ∀ j, x ≠ c j) (spoke : H.Adj (c i) x) :
      i ∈ roots467 := by
    have chk : types_467_7_bank.all (fun s =>
      decide (∀ i : F, i ∈ potential (k := 5) B s → i ∈ roots467)) = true := by
      decide +kernel
    obtain ⟨ha, hb⟩ := actual i x off spoke
    exact (of_decide_eq_true (List.all_eq_true.mp chk _ ha)) i hb
  have nx (x : V) (off : ∀ j, x ≠ c j) (spoke : H.Adj (c 2) x) :
      ¬ G.Adj x (c 8) := by
    have chk : types_467_7_bank.all (fun s =>
      decide ((2 : F) ∈ potential (k := 5) B s → (8 : F) ∉ s)) = true := by decide +kernel
    obtain ⟨a,b⟩ := actual 2 x off spoke
    intro h
    exact (of_decide_eq_true (List.all_eq_true.mp chk _ a)) b
      ((mem_contacts (k := 5) c x 8).2 h.symm)
  have ny (y : V) (off : ∀ j, y ≠ c j) (spoke : H.Adj (c 8) y) :
      ¬ G.Adj (c 2) y ∧ G.Adj (c 3) y := by
    have chk : types_467_7_bank.all (fun s =>
      decide ((8 : F) ∈ potential (k := 5) B s → (2 : F) ∉ s ∧ (3 : F) ∈ s)) = true := by
      decide +kernel
    obtain ⟨a,b⟩ := actual 8 y off spoke
    obtain ⟨not2,yes3⟩ := (of_decide_eq_true (List.all_eq_true.mp chk _ a)) b
    exact ⟨fun h => not2 ((mem_contacts (k := 5) c y 2).2 h),
      (mem_contacts (k := 5) c y 3).1 yes3⟩
  have few : spokeCount (k := 5) H c 2 ≤ 1 ∨ spokeCount (k := 5) H c 8 ≤ 1 := by
    by_contra! both
    obtain ⟨x₁,x₂,neqx,offx₁,offx₂,ex₁,ex₂⟩ := two_spokes_of_count (k := 5) c 2 both.1
    obtain ⟨y₁,y₂,neqy,offy₁,offy₂,ey₁,ey₂⟩ := two_spokes_of_count (k := 5) c 8 both.2
    let E : Fin 4 ↪ F := ⟨![2,8,9,3],by decide +kernel⟩
    let s := E.trans c
    have ha : G.Adj (s 1) (s 2) := (amb 8 9).1 (by decide +kernel)
    have hb : G.Adj (s 2) (s 3) := (amb 9 3).1 (by decide +kernel)
    have non : ¬ G.Adj (s 0) (s 1) := fun h =>
      (by decide +kernel : ¬ adj B 2 8 = true) ((amb 2 8).2 h)
    exact MatchFiveGeometry.separated_classes_no_two_each s ha hb sub strong free non
      (fun i => offx₁ (E i)) (fun i => offx₂ (E i)) (fun i => offy₁ (E i)) (fun i => offy₂ (E i))
      neqx neqy (nx x₁ offx₁ ex₁) (nx x₂ offx₂ ex₂)
      (ny y₁ offy₁ ey₁).1 (ny y₂ offy₂ ey₂).1 ex₁ ex₂ ey₁ ey₂ (ny y₂ offy₂ ey₂).2
  rcases few with h | h
  · exact bound_from_one_short_root (k := 5) B c amb hpair sub strong cover
      Δ (capTarget Δ) cap roots467 2 allowed h (by interval_cases Δ <;> decide +kernel)
  · exact bound_from_one_short_root (k := 5) B c amb hpair sub strong cover
      Δ (capTarget Δ) cap roots467 8 allowed h (by interval_cases Δ <;> decide +kernel)

#print axioms row467_low_upper
end C8Skeleton.ContactMask
