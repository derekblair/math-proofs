import MathProofs.HasseJump.BagLeafManyCount
import MathProofs.HasseJump.BagLeafManySearch

/-! # The cubic bound for the actual lists passed up the guide

Child scans expose a duplicate-free subset of their output alphabet.
This gives a bound on the sum of directory sizes for the tuples that
actually reach the parent, irrespective of their order.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many
open Finset Guide Interior Interior.Edit

variable {m n k : ℕ} {G : Fin n → Fin n → Bool} {U S : Area n}

theorem records_nodup (d : Network G k U S) : (records d).Nodup := by
  cases d
  rw [records,offers]
  exact List.nodup_dedup _

theorem records_subset {a : Site m n} {price : Area n → ℕ} {out : List (Target n)}
    {sep : Separated ⟨a,G,k,price⟩} {kids : ∀ i, Network G k (a.side i) (a.adh i)} :
    records (.node a price out sep kids) ⊆ out := by
  intro t h
  rw [records,mem_offers] at h
  obtain ⟨_,v,_,hit,rfl⟩ := h
  obtain ⟨pool,ok,m⟩ := mem_solve.mp hit
  obtain ⟨⟨_,_,b⟩,_⟩ := mem_roots.mp m
  exact ok v (in_list b)

theorem weight_upper (w : Target n → ℕ) (l : List (Target n)) :
    ∑ t ∈ l.toFinset, w t ≤ (l.map w).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases h : t ∈ l.toFinset
    · rw [insert_eq_of_mem h]
      exact ih.trans (Nat.le_add_left _ _)
    rw [sum_insert h]
    exact Nat.add_le_add le_rfl ih

theorem available_weight {d : Network G k U S} {c : Config n}
    (sub : records d ⊆ alphabet c) :
    ((records d).map fun s => (slots s).length).sum ≤ (choices c).length := by
  let w := fun s : Target n => (slots s).length
  have inc : (records d).toFinset ⊆ (alphabet c).toFinset :=
    fun _ h => List.mem_toFinset.mpr (sub (List.mem_toFinset.mp h))
  rw [← List.sum_toFinset _ (records_nodup d)]
  refine (sum_le_sum_of_subset inc).trans ((weight_upper w (alphabet c)).trans_eq ?_)
  simp only [w,choices,List.length_flatMap,List.map_map,Function.comp_def,List.length_map,alphabet]

theorem available_bound (a : Site m n) (kids : ∀ i, Network G k (a.side i) (a.adh i))
    (input : Fin m → Config n) (out : Config n)
    (sub : ∀ i, records (kids i) ⊆ alphabet (input i))
    (cheap : ∀ i, Cheap (input i) (input i).outgoing.card)
    (price : Cheap out out.outgoing.card) :
    ((vectors m fun i => records (kids i)).map fun s =>
      (directory a.area (alphabet out) s).length).sum ≤
      2^(90*(a.area.card + cube out.outgoing + ∑ i, cube (input i).outgoing)) := by
  let L := fun i => records (kids i)
  let C := (masks a.area).length * (masks a.area).length * (heads out).length
  have h := scaled_sum (fun s : Fin m → Target n => ∏ i, (slots (s i)).length)
    (vectors m L) C 1
  simp only [Nat.mul_one] at h
  simp only [directory_length,alphabet,List.length_map]
  refine h.le.trans ?_
  rw [vectors_sum _ (fun s => (slots s).length)]
  exact (Nat.mul_le_mul_left C (prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    (fun i _ => available_weight (sub i)))).trans (directory_bound a.area input out cheap price)

end HasseJump.Frontier.Detour.Leaf.Port.Many
