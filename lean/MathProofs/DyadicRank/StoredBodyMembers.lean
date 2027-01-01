import MathProofs.DyadicRank.StoredBodyColors

/-! Count original roles across the entire doubled response. Each
position of the collision word contributes once, even when many
positions choose the same block. -/
namespace DyadicRank.StoredBody
open StoredBit StoredLift
open Finset
variable {p : ℕ} {u : List ℕ}

theorem member_bound (hu : u.length = p) {i k : ℕ} (hk : k ∈ members u i) :
    k < p+2 := by
  unfold members at hk
  split at hk
  · rw [List.mem_singleton] at hk
    omega
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
  have := List.mem_range.mp (List.mem_filter.mp hj).1
  omega

theorem fiber_sum {α : Type} (xs : List α) (f : α → ℕ) (h : ∀ x ∈ xs, f x < p) :
    ∑ i ∈ range p, (xs.filter fun x => f x == i).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have he (i : ℕ) : ((x :: xs).filter fun y => f y == i).length =
        (xs.filter fun y => f y == i).length + if f x = i then 1 else 0 := by
      by_cases e : f x = i <;> simp [List.filter_cons,e]
    simp only [he,sum_add_distrib,ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp [h x List.mem_cons_self]

theorem member_sum (hu : u ∈ partitions p) :
    ∑ i ∈ range (p+2), (members u i).length = p+2 := by
  obtain ⟨hl,hr⟩ := (mem_partitions _ _).mp hu
  have h (i : Fin p) (_ : i ∈ List.finRange p) : StoredWalk.color u i < p := by
    have hi : i.val < u.length := by rw [hl]; exact i.isLt
    have hm : StoredWalk.color u i ∈ u := by
      simp only [StoredWalk.color,List.getElem?_eq_getElem hi,Option.getD_some]
      exact List.getElem_mem ..
    exact (Mix.below_opened hm).trans_le ((opened_le hr).trans_eq hl)
  have hf := fiber_sum (List.finRange p) (StoredWalk.color u) h
  rw [Nat.add_comm p 2,sum_range_add]
  have h₂ : ∑ i ∈ range 2, (members u i).length = 2 := by
    rw [sum_range_succ,sum_range_succ,sum_range_zero]
    rfl
  rw [h₂]
  simp only [Nat.add_comm 2, members_eq hl,List.length_map,StoredWalk.fiber,hf,
    List.length_finRange]

end DyadicRank.StoredBody
