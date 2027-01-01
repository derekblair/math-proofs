import MathProofs.HasseJump.BagLeafPriceGuide
import Mathlib.Data.List.Sublists

/-! # Precompute all mask prices of an edge

Enumerate sublists of the sorted adhesion. Each row retains the mask,
price, deletion witness and measured search cost from a single flow run.
The bound for the sum uses the empty-mask price of this very edge.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Price
open Finset Guide

variable {n : ℕ} {G : Fin n → Fin n → Bool} {D S C : Area n}

def masks (S : Area n) := (S.sort (· ≤ ·)).sublists.map List.toFinset

theorem mem_masks : C ∈ masks S ↔ C ⊆ S := by
  constructor
  · intro h
    obtain ⟨xs,m,rfl⟩ := List.mem_map.mp h
    intro x mx
    exact (mem_sort _).mp ((List.mem_sublists.mp m).subset (List.mem_toFinset.mp mx))
  intro sub
  refine List.mem_map.mpr ⟨(S.sort (· ≤ ·)).filter (fun x => decide (x ∈ C)),
    List.mem_sublists.mpr List.filter_sublist,?_⟩
  ext x
  simp only [List.mem_toFinset,List.mem_filter,mem_sort,decide_eq_true_eq]
  exact ⟨And.right,fun m => ⟨sub m,m⟩⟩

theorem masks_length (S : Area n) : (masks S).length = 2^S.card := by
  rw [masks,List.length_map,List.length_sublists,length_sort]

abbrev Row (n : ℕ) := Area n × ℕ × Area n × ℕ

def row (G : Fin n → Fin n → Bool) (D S C : Area n) : Row n :=
  let r := run G D S C
  (C,r.2.1-1,deleted C (r.1.getD ∅),r.2.2)

def table (G : Fin n → Fin n → Bool) (D S : Area n) :=
  (masks S).map (row G D S)

theorem table_length (G : Fin n → Fin n → Bool) (D S : Area n) :
    (table G D S).length = 2^S.card := by
  rw [table,List.length_map,masks_length]

def fetch (rows : List (Row n)) (C : Area n) := rows.find? (fun r => decide (r.1 = C))

theorem fetch_eq (G : Fin n → Fin n → Bool) (D : Area n) (sub : C ⊆ S) :
    fetch (table G D S) C = some (C,price G D S C,witness G D S C,(run G D S C).2.2) := by
  unfold fetch
  cases e : (table G D S).find? (fun r => decide (r.1 = C)) with
  | none =>
    have m : row G D S C ∈ table G D S := List.mem_map.mpr ⟨C,mem_masks.mpr sub,rfl⟩
    have hit : (row G D S C).1 = C := rfl
    exact (List.find?_eq_none.mp e _ m (decide_eq_true hit)).elim
  | some r =>
    have hit : r.1 = C := of_decide_eq_true (List.find?_some e)
    obtain ⟨B,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some e)
    change B = C at hit
    subst B
    rfl

def cached (rows : List (Row n)) (C : Area n) :=
  ((fetch rows C).map fun r => r.2.1).getD 0

theorem cached_eq (G : Fin n → Fin n → Bool) (W : Area n) (d : GuideTree n) (P : Area n) :
    cached (table G d.names (P ∩ d.bag)) (W ∩ (P ∩ d.bag)) = rate G W d P := by
  rw [cached,fetch_eq G _ inter_subset_right]
  rfl

def inspectionBound (n μ : ℕ) := (μ+1)*((2*n+1)*((2*n+n*n)*(n+1)+n+1))

theorem row_work (G : Fin n → Fin n → Bool) (D S C : Area n) :
    (row G D S C).2.2.2 ≤ inspectionBound n (price G D S ∅) := by
  have h := (Flow.run_spec source sink (n+1) (net G D S C)).2.2
  rw [card_port,show 2*n+2-1 = 2*n+1 by omega] at h
  have le : (run G D S C).2.1 ≤ price G D S ∅ + 1 := by
    have a : price G D S C ≤ price G D S ∅ := price_anti (empty_subset _)
    unfold price at a ⊢
    omega
  exact h.trans (Nat.mul_le_mul le (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (net_length G D S C) _)))

/-- Only residual arc inspections and discovery unwinds are counted. -/
theorem table_work (G : Fin n → Fin n → Bool) (D S : Area n) :
    ((table G D S).map fun r => r.2.2.2).sum ≤ 2^S.card * inspectionBound n (price G D S ∅) := by
  rw [← table_length G D S]
  apply HasseTreedepth.Param.sum_map_le_of_mem
  intro r m
  obtain ⟨C,_,rfl⟩ := List.mem_map.mp m
  exact row_work G D S C

end HasseJump.Frontier.Detour.Leaf.Port.Price
