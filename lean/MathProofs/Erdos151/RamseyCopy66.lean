import MathProofs.Erdos151.RamseyForced66
import MathProofs.Erdos151.RamseyCritical

/-! The 55 forced entries give a spanning copy of base34,
whether or not the last entry is present. Use the order certificate
on the forced rows and transfer its edges in one direction. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last.Wide
open Slot

def numbering : List Slot :=
  [spoke 3, inner 8, inner 7, inner 0, inner 20, inner 10, inner 2, inner 13,
   spoke 4, spoke 5, inner 22, inner 6, inner 3, inner 11, spoke 2, spoke 0,
   inner 21, inner 19, inner 24, inner 16, spoke 7, inner 15, spoke 6, inner 9,
   inner 23, inner 12, inner 4, inner 17, root, inner 1, inner 18, inner 5,
   inner 14, spoke 1]

set_option maxHeartbeats 5000000 in
theorem numbered : matchesOrder exceptional required _root_.Erdos151.base34 numbering = true := by decide +kernel

variable {A : SimpleGraph (Fin 34)} {v : Fin 34} {f : ℕ → Fin 34}
    {ws : List (Fin 34)} {B : Fin 34 → ℕ}

private theorem kept (h : Thin A univ 8) (r : Layout A (dual A univ v) exceptional f)
    (nd : ws.Nodup) (allW : ws.toFinset = neighborsIn A univ v)
    (enc : CoversRows A univ v exceptional f B) (rowsEq : ws.map B = enlarged)
    {a b : Slot} (i : valid exceptional required a = true)
    (j : valid exceptional required b = true) (hit : link exceptional required a b = true) :
    A.Adj (value v f ws a) (value v f ws b) := by
  have len : required.length = ws.length := by
    have e := congrArg List.length rowsEq
    rw [List.length_map] at e
    exact e.symm
  have cross (x y) (u : x < required.length) (w : y < exceptional.length)
      (bit : (required.getD x 0).testBit y = true) : A.Adj (ws.getD x v) (f y) := by
    have ux : x < ws.length := len ▸ u
    have eq : (ws.map B).getD x 0 = B (ws.getD x v) := by
      rw [← List.getElem_eq_getD (h := show x < (ws.map B).length by simpa using ux),
        List.getElem_map,← List.getElem_eq_getD (h := ux)]
    refine (mem_neighbors.mp (forced_point h (mem_univ v) r enc nd allW (spoke_mem allW ux)
      (i := y) ?_)).2
    rw [← eq,rowsEq]
    exact necessary x u y w bit
  cases a <;> cases b <;> simp only [valid,decide_eq_true_eq] at i j
  · simp [link] at hit
  · simp [link] at hit
  · exact (mem_neighbors.mp (spoke_mem allW (len ▸ j))).2
  · simp [link] at hit
  · exact (r.edge _ i _ j).mp hit
  · exact (cross _ _ j i hit).symm
  · exact (mem_neighbors.mp (spoke_mem allW (len ▸ i))).2.symm
  · exact cross _ _ i j hit
  · simp [link] at hit

private theorem copy {X : Fin 34 → Finset (Fin 34)} {lo hi : ℕ} (graph : ResidualGraph lo hi X)
    (h : Thin graph.graph univ 8) (r : Layout graph.graph (dual graph.graph univ v) exceptional f)
    (nd : ws.Nodup) (allW : ws.toFinset = neighborsIn graph.graph univ v)
    (enc : CoversRows graph.graph univ v exceptional f B)
    (rowsEq : ws.map B = enlarged) : Contains34 X := by
  let pos := fun i : Fin 34 => numbering.getD i.val root
  let F := fun i => value v f ws (pos i)
  have test := numbered
  unfold matchesOrder at test
  have here (i : Fin 34) : i.val ∈ List.range (_root_.Erdos151.base34).length :=
    List.mem_range.mpr (show i.val < 34 from i.isLt)
  have each (i : Fin 34) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp test i.val (here i))
  have cells (i j : Fin 34) : (pos i = pos j → i.val = j.val) ∧
      bitGraph 34 _root_.Erdos151.base34 i j = link exceptional required (pos i) (pos j) := by
    have z := List.all_eq_true.mp (each i).2 j.val (here j)
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp z).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp z).2⟩
  have ok (i : Fin 34) : valid exceptional (ws.map B) (pos i) = true := by
    rw [rowsEq]
    have eq : valid exceptional enlarged (pos i) = valid exceptional required (pos i) := by
      cases pos i <;> rfl
    rw [eq]
    exact (each i).1
  have inj : Function.Injective F := by
    intro i j same
    exact Fin.ext ((cells i j).1 (injective r nd allW (ok i) (ok j) same))
  refine ⟨Equiv.ofBijective F (Finite.injective_iff_bijective.mp inj),?_⟩
  intro i j edge
  exact kept h r nd allW enc rowsEq (a := pos i) (b := pos j) (each i).1 (each j).1
    ((cells i j).2.symm.trans edge)

theorem contains_of_cut {X : Fin 34 → Finset (Fin 34)} {lo hi : ℕ}
    (graph : ResidualGraph lo hi X) (h : Thin graph.graph univ 8)
    (cut : cut66 graph.graph univ v) : Contains34 X := by
  obtain ⟨f,r⟩ := unique_cut h (by simp) (mem_univ _) cut
  choose! z mem cover cost using row_choice h (mem_univ v) r true
  let p := fun w => charged exceptional 7 true (z w)
  let bits := fun w => (p w).bits
  have enc : CoversRows graph.graph univ v exceptional f bits := cover
  have sum : (∑ w ∈ neighborsIn graph.graph univ v, (p w).size) = 0 :=
    sum_eq_zero fun _ _ => rfl
  obtain ⟨ws,nd,allW,hit⟩ := chooseRows_complete p cut.1 sum
    (k := 7) (pool := (choices exceptional true).map (charged exceptional 7 true))
    (fun w i => List.mem_map.mpr ⟨z w,mem w i,rfl⟩)
    (fun _ _ => Nat.zero_le _) (disjoint_hits h (mem_univ v) r enc)
  have found : ws.map bits ∈ survivors exceptional 7 8 54 true :=
    List.mem_filter.mpr ⟨within_of_exact hit (Nat.zero_le _),respects_rows h (mem_univ v) r enc nd allW⟩
  rw [unique_rows,List.mem_singleton] at found
  exact copy graph h r nd allW enc found

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last.Wide
