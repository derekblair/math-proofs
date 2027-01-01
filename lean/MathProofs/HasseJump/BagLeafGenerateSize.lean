import MathProofs.HasseJump.BagLeafGenerate

/-! # Counting the complete script enumeration, including duplicates

With a boundary of size a and prices at most μ, the base contributes
O(μ + log(a+2)) bits per unit of budget. The two child exponents
add to the remaining budget, even for an empty child list.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Edit
open Finset Slack

variable {n d j μ : ℕ} {c : Config n} {C : Area n}

theorem flat_bound {α β : Type} (L : List α) (f : α → List β) (b : ℕ)
    (h : ∀ x ∈ L, (f x).length ≤ b) :
    (L.flatMap f).length ≤ L.length * b := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun y m => h y (List.mem_cons_of_mem _ m)) (h _ List.mem_cons_self)

def wordsLimit (μ : ℕ) := (2*μ+2) * (2^(2*μ+2) * 2^(2*μ+2))

def base (S : Area n) (μ : ℕ) :=
  2*(μ+1) + (S.card + S.card) + wordsLimit μ * (1 + budget S)

theorem letters_bound (le : c.price C ≤ μ) : (letters c C).length ≤ 2*(μ+1) := by
  rw [letters,length_sort]
  exact (loads_card _ _).trans (by omega)

theorem groups_bound (le : c.price C ≤ μ) : (groups c C).length ≤ wordsLimit μ := by
  rw [groups,length_sort]
  have k : 2*c.price C+2 ≤ 2*μ+2 := by omega
  have b := Nat.pow_le_pow_right (show 0 < 2 by decide) k
  exact (sparse_card _ _).trans (Nat.mul_le_mul k (Nat.mul_le_mul b b))

def Cheap (c : Config n) (μ : ℕ) := ∀ D ⊆ c.outgoing, c.price D ≤ μ

theorem stage_bound (cheap : Cheap c μ) (sub : C ⊆ c.outgoing)
    (small : d+1 ≤ budget c.outgoing) (prev : Area n → ℕ → List (Head n))
    (bound : ∀ D ⊆ c.outgoing, ∀ i ≤ d, (prev D i).length ≤ base c.outgoing μ ^ i) :
    (stage c C d prev).length ≤ base c.outgoing μ ^ (d+1) := by
  let b := base c.outgoing μ
  have pos : 0 < b := by unfold b base; omega
  have mv := flat_bound (moves c.outgoing C) (fun E => prev E d) (b^d)
    (fun _ h => bound _ (move_sub sub h) _ le_rfl)
  rw [moves,List.length_append,List.length_map,List.length_map,length_sort] at mv
  have pair (w : List ℕ) (k : ℕ) (h : k ∈ List.range (d+1)) :
      (assemble C w (prev C k) (prev C (d-k))).length ≤ b^d := by
    have le : k ≤ d := Nat.le_of_lt_succ (List.mem_range.mp h)
    refine (flat_bound (prev C k) _ (b^(d-k)) ?_).trans ?_
    · intro l _
      rw [List.length_map]
      exact bound _ sub _ (Nat.sub_le _ _)
    refine (Nat.mul_le_mul_right _ (bound _ sub _ le)).trans ?_
    change b^k * b^(d-k) ≤ _
    rw [← pow_add,Nat.add_sub_of_le le]
  rw [stage,List.length_append,List.length_append,List.length_map,pow_succ',base,
    Nat.add_mul,Nat.add_mul]
  refine Nat.add_le_add (Nat.add_le_add ((letters_bound (cheap _ sub)).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos pos))) mv) ?_
  rw [Nat.mul_assoc (wordsLimit μ)]
  refine (flat_bound _ _ ((1 + budget c.outgoing)*b^d) ?_).trans
    (Nat.mul_le_mul_right _ (groups_bound (cheap _ sub)))
  intro w _
  rw [List.length_append,List.length_map,Nat.add_mul,one_mul]
  refine Nat.add_le_add (bound _ sub _ le_rfl) ?_
  refine (flat_bound _ _ _ (pair w)).trans ?_
  rw [List.length_range]
  exact Nat.mul_le_mul_right _ small

theorem generate_bound (cheap : Cheap c μ) (sub : C ⊆ c.outgoing)
    (small : d ≤ budget c.outgoing) :
    (generate c j C d).length ≤ base c.outgoing μ ^ d := by
  induction j generalizing d C with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    cases d with
    | zero => exact Nat.zero_le _
    | succ d =>
      rw [generate]
      exact stage_bound cheap sub small _ fun _ m _ le =>
        ih m (le.trans (Nat.le_of_succ_le small))

theorem heads_bound (cheap : Cheap c μ) :
    (heads c).length ≤ base c.outgoing μ ^ budget c.outgoing :=
  generate_bound cheap (empty_subset _) le_rfl

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Edit
