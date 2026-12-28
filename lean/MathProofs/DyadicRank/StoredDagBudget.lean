import MathProofs.DyadicRank.StoredDagCompile

/-! A common pool of subexpressions is paid just once, even when a
different product uses it at every position of a long accumulation. -/
noncomputable section
namespace DyadicRank.StoredDag
open Finset Tape
open Tape.Formula (collect)
open scoped Classical
variable {I V : Type}

theorem keys_le (a : Formula I) : (keys a).card ≤ a.size := by
  induction a with
  | leaf i => simp [keys]
  | lit z => simp [keys,Formula.size]
  | node m a b ia ib =>
    rw [keys,Formula.size]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_union_le _ _).trans (Nat.add_le_add ia ib)))

theorem collect_le (pool : Finset (Formula I)) (f : V → Formula I)
    (extra : V → Finset (Formula I)) (d : ℕ) (xs : List V)
    (hf : ∀ j ∈ xs, keys (f j) ⊆ pool ∪ extra j)
    (hd : ∀ j ∈ xs, (extra j).card ≤ d) :
    (pool ∪ keys (collect f xs)).card ≤ pool.card+1+xs.length*(d+1) := by
  induction xs with
  | nil =>
    rw [collect,after_lit,List.length_nil,zero_mul,add_zero]
    exact card_insert_le _ _
  | cons j xs ih =>
    have ht := ih (fun v hv => hf v (List.mem_cons_of_mem _ hv))
      (fun v hv => hd v (List.mem_cons_of_mem _ hv))
    have hj := hf j List.mem_cons_self
    have he : pool ∪ keys (collect f xs) ∪ keys (f j) ⊆
        (pool ∪ keys (collect f xs)) ∪ extra j := by
      intro t h
      rcases mem_union.mp h with h | h
      · exact mem_union_left _ h
      · rcases mem_union.mp (hj h) with h | h
        · exact mem_union_left _ (mem_union_left _ h)
        · exact mem_union_right _ h
    rw [collect,after_node,List.length_cons,Nat.succ_mul]
    refine (card_insert_le _ _).trans ?_
    have hc := (card_le_card he).trans ((card_union_le _ _).trans
      (Nat.add_le_add ht (hd j List.mem_cons_self)))
    omega

end DyadicRank.StoredDag
