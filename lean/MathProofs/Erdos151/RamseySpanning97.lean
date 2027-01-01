import MathProofs.Erdos151.RamseyForcePoint
import MathProofs.Erdos151.RamseyCutNumbering
import MathProofs.Erdos151.RamseyRegular119

/-! Transfer a spanning subgraph using only the indispensable entries of
eight enlarged rows. Extra edges in the table and on the spokes are allowed. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97
open Slot

def spans (g required : List ℕ) (order : List Slot) : Bool :=
  (List.range base34.length).all fun i =>
    let a := order.getD i root
    valid g required a && (List.range base34.length).all fun j =>
      let b := order.getD j root
      decide (a = b → i = j) &&
        decide ((base34.getD i 0).testBit j = true → link g required a b = true)

def Support (g enlarged : List ℕ) : Prop :=
  ∃ (required : List ℕ) (order : List Slot),
    required.length = enlarged.length ∧ spans g required order = true ∧
    ∀ j < required.length, ∀ i < g.length, (required.getD j 0).testBit i = true →
      i ∈ forcedBits g.length (tightTests g 7 enlarged) (enlarged.getD j 0)

noncomputable section
open scoped Classical
variable {A : SimpleGraph (Fin 34)} {v : Fin 34} {f : ℕ → Fin 34}
    {ws : List (Fin 34)} {B : Fin 34 → ℕ} {g required : List ℕ}

private theorem kept (h : Thin A univ 8) (r : Layout A (dual A univ v) g f)
    (nd : ws.Nodup) (allW : @List.toFinset _ (fun a b => Classical.propDecidable (a = b)) ws = neighborsIn A univ v)
    (enc : CoversRows A univ v g f B) (len : required.length = ws.length)
    (need : ∀ j < required.length, ∀ i < g.length, (required.getD j 0).testBit i = true →
      i ∈ forcedBits g.length (tightTests g 7 (ws.map B)) ((ws.map B).getD j 0))
    {a b : Slot} (i : valid g required a = true)
    (j : valid g required b = true) (hit : link g required a b = true) :
    A.Adj (value v f ws a) (value v f ws b) := by
  have cross (x y) (u : x < required.length) (w : y < g.length)
      (bit : (required.getD x 0).testBit y = true) : A.Adj (ws.getD x v) (f y) := by
    have ux : x < ws.length := len ▸ u
    have eq : (ws.map B).getD x 0 = B (ws.getD x v) := by
      rw [← List.getElem_eq_getD (h := show x < (ws.map B).length by simpa using ux),
        List.getElem_map,← List.getElem_eq_getD (h := ux)]
    exact (mem_neighbors.mp (forced_point h (mem_univ v) r enc nd allW (spoke_mem allW ux)
      (i := y) (eq ▸ need x u y w bit))).2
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

variable {X : Fin 34 → Finset (Fin 34)} {lo hi : ℕ}

theorem Support.copy (graph : ResidualGraph lo hi X)
    (r : Layout graph.graph (dual graph.graph univ v) g f)
    (nd : ws.Nodup) (allW : @List.toFinset _ (fun a b => Classical.propDecidable (a = b)) ws = neighborsIn graph.graph univ v)
    (enc : CoversRows graph.graph univ v g f B)
    (cert : Support g (ws.map B)) : Contains34 X := by
  obtain ⟨req,order,len,test,need⟩ := cert
  let pos := fun i : Fin 34 => order.getD i.val root
  let F := fun i => value v f ws (pos i)
  unfold spans at test
  have here (i : Fin 34) : i.val ∈ List.range base34.length :=
    List.mem_range.mpr (show i.val < 34 from i.isLt)
  have each (i : Fin 34) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp test i.val (here i))
  have cells (i j : Fin 34) : (pos i = pos j → i.val = j.val) ∧
      (bitGraph 34 base34 i j = true → link g req (pos i) (pos j) = true) := by
    have z := List.all_eq_true.mp (each i).2 j.val (here j)
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp z).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp z).2⟩
  have ok (i : Fin 34) : valid g (ws.map B) (pos i) = true := by
    have eq : valid g (ws.map B) (pos i) = valid g req (pos i) := by
      cases pos i <;> simp only [valid,len]
    exact eq.trans (each i).1
  have inj : Function.Injective F := by
    intro i j same
    exact Fin.ext ((cells i j).1 (injective r nd allW (ok i) (ok j) same))
  refine ⟨Equiv.ofBijective F (Finite.injective_iff_bijective.mp inj),?_⟩
  intro i j edge
  rw [List.length_map] at len
  exact kept graph.thin34 r nd allW enc len need (a := pos i) (b := pos j)
    (each i).1 (each j).1 ((cells i j).2 edge)

theorem of_layout (graph : ResidualGraph lo hi X)
    (r : Layout graph.graph (dual graph.graph univ v) g f)
    (degree : (neighborsIn graph.graph univ v).card = 8)
    (cert : ∀ xs ∈ survivors g 7 8 54 true, Support g xs) : Contains34 X := by
  have h := graph.thin34
  choose! z mem cover cost using row_choice h (mem_univ v) r true
  let p := fun w => charged g 7 true (z w)
  let bits := fun w => (p w).bits
  have enc : CoversRows graph.graph univ v g f bits := cover
  have sum : (∑ w ∈ neighborsIn graph.graph univ v, (p w).size) = 0 :=
    sum_eq_zero fun _ _ => rfl
  obtain ⟨ws,nd,allW,hit⟩ := chooseRows_complete p degree sum
    (k := 7) (pool := (choices g true).map (charged g 7 true))
    (fun w i => List.mem_map.mpr ⟨z w,mem w i,rfl⟩)
    (fun _ _ => Nat.zero_le _) (disjoint_hits h (mem_univ v) r enc)
  exact Support.copy graph r nd allW enc (cert _ (List.mem_filter.mpr
    ⟨within_of_exact hit (Nat.zero_le _),respects_rows h (mem_univ v) r enc nd allW⟩))

end
end Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97
