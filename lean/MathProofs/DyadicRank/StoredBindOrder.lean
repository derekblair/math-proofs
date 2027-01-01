import MathProofs.DyadicRank.StoredSynthEmit

/-! Put the two rows of auxiliary expressions in increasing order.
Slot zero is reserved for the final answer. -/
namespace DyadicRank.StoredBind
open Tape Tape.Formula
variable {n : ℕ} {I : Type}

abbrev Aux (n : ℕ) := Bool × Fin n

def index (a : Aux n) := (if a.1 then n else 0) + a.2.val + 1

def order (n : ℕ) : List (Aux n) :=
  (List.finRange n).map (Prod.mk false) ++ (List.finRange n).map (Prod.mk true)

theorem index_le (a : Aux n) : index a ≤ 2*n := by
  unfold index
  split <;> omega

theorem ascending (n : ℕ) :
    (order n).Pairwise (fun a b => index a < index b) := by
  rw [order,List.pairwise_append,List.pairwise_map,List.pairwise_map]
  refine ⟨?_,?_,?_⟩
  · exact (List.pairwise_lt_finRange n).imp fun {i j} h =>
      Nat.succ_lt_succ (Nat.add_lt_add_left (show i.val < j.val from h) 0)
  · exact (List.pairwise_lt_finRange n).imp fun {i j} h =>
      Nat.succ_lt_succ (Nat.add_lt_add_left (show i.val < j.val from h) n)
  · intro a ha b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    change 0 + i.val + 1 < n + j.val + 1
    omega

theorem listed (a : Aux n) : a ∈ order n := by
  obtain ⟨b,i⟩ := a
  cases b <;> simp [order]

def mass (f : Aux n → Formula I) :=
  ((order n).map fun a => (f a).size).sum

theorem mass_eq (f : Aux n → Formula I) : mass f = ∑ a, (f a).size := by
  have hd : (order n).Nodup :=
    (ascending n).imp fun h e => h.ne (congrArg index e)
  have he : (order n).toFinset = Finset.univ := by
    ext a
    simp only [List.mem_toFinset,listed,Finset.mem_univ]
  rw [mass,← List.sum_toFinset _ hd,he]

end DyadicRank.StoredBind
