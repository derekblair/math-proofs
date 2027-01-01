import MathProofs.DyadicRank.StoredChainGuardLocal
import MathProofs.DyadicRank.MomentSepCounter
import MathProofs.DyadicRank.TileController

/-! Discover each distinct row length once. The selection pass
compares cached counts and does not traverse the neighbors' lists. -/
namespace DyadicRank.StoredChain
open Finset Batch
open Route (Input Panel Trie fetch write)
open MomentSep (tally tally_eq)
open Sieve.Pinned.Discovery (keys keys_length prepare)
variable {n : ℕ}

def census (b : Panel n) : List (Fin n) → Trie ℕ
  | [] => .nil
  | x::xs =>
    let u := tally (bits n) (keys b x)
    (write (census b xs) x u.1).1

def lookupDegree (t : Trie ℕ) (x : Fin n) := (fetch t x).1.getD 0

theorem degree_fit (N : Input n) (x : Fin n) : degree N x < 2^bits n :=
  ((card_le_univ (N x).toFinset).trans_eq (Fintype.card_fin n)).trans_lt (lt_two_pow n)

theorem census_hit (N : Input n) (xs : List (Fin n)) (x : Fin n) (hx : x ∈ xs) :
    lookupDegree (census (prepare N).1 xs) x = degree N x := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    have h : (keys (prepare N).1 a).length < 2^bits n := by
      rw [keys_length]
      exact degree_fit N a
    rw [lookupDegree,census,Route.fetch_write]
    split
    next e =>
      rewrite [e,tally_eq _ h,keys_length]
      rfl
    next e => exact ih ((List.mem_cons.mp hx).resolve_left e)

theorem census_eq (N : Input n) :
    lookupDegree (n := n) (census (prepare N).1 (List.finRange n)) = degree N :=
  funext fun x => census_hit N _ x (List.mem_finRange x)

def champion (d : Fin n → ℕ) (a : Fin n) : List (Fin n) → Fin n
  | [] => a
  | y::ys =>
    let z := champion d a ys
    if (TileController.below (bits n) (d z) (d y)).1 then y else z

theorem champion_spec (N : Input n) (a : Fin n) (xs : List (Fin n)) :
    let c := champion (degree N) a xs
    c ∈ a::xs ∧ ∀ y ∈ a::xs, degree N y ≤ degree N c := by
  induction xs with
  | nil => simp [champion]
  | cons y ys ih =>
    let z := champion (degree N) a ys
    have h : z ∈ a::ys := ih.1
    have hz : z ∈ a::y::ys := by
      rcases List.mem_cons.mp h with h | h
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr h)))
    have ht (b : Fin n) (hb : b ∈ a::y::ys) : b = y ∨ b ∈ a::ys := by
      simp only [List.mem_cons] at hb ⊢
      tauto
    rw [champion,TileController.below_spec _ _ _ (degree_fit N z) (degree_fit N y)]
    simp only [decide_eq_true_eq]
    split
    next hl =>
      refine ⟨List.mem_cons_of_mem _ List.mem_cons_self,fun b hb => ?_⟩
      rcases ht b hb with rfl | h'
      · exact le_rfl
      · exact (ih.2 b h').trans hl.le
    next hl =>
      refine ⟨hz,fun b hb => ?_⟩
      rcases ht b hb with rfl | h'
      · exact le_of_not_gt hl
      · exact ih.2 b h'

end DyadicRank.StoredChain
