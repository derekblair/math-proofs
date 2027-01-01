import MathProofs.DyadicRank.StoredHeadWrite

/-! An A-bit pointer and an absent value fit in the same
option encoding as a key with alphabet size 2^A. -/
noncomputable section
namespace DyadicRank.StoredHead
open Arena (Word)
open Batch (bits)
open MomentStream (Reads readWord readWord_eq inputCost)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {I : Type} [DecidableEq I] {m B k : ℕ} {s : Bank}

def restore (m : ℕ) (s : Bank) :
    List I → Option (Word B) → (I → Option (Fin m)) × ℕ
  | [], _ => (fun _ => none,0)
  | i::is, a =>
    let z := readWord m s a
    let r := restore m s is z.2.1
    (Function.update r.1 i z.1,z.2.2+r.2)

theorem restore_spec (c : I → Option (Fin m)) (is : List I)
    (hr : Reads B s k (is.map c)) :
    let z := restore m s is (addr B k)
    (∀ i ∈ is, z.1 i = c i) ∧ z.2 = is.length * inputCost B (bits m) := by
  induction is generalizing k with
  | nil => simp [restore]
  | cons i is ih =>
    rw [List.map_cons] at hr
    obtain ⟨he,ht⟩ := readWord_eq hr
    obtain ⟨hv,hc⟩ := ih ht
    simp only [restore,he,List.length_cons,Nat.succ_mul]
    refine ⟨?_,?_⟩
    · intro j hj
      by_cases e : j = i
      · subst j
        rw [Function.update_self]
      · rw [Function.update_of_ne e]
        exact hv j ((List.mem_cons.mp hj).resolve_left e)
    · rw [hc,Nat.add_comm]

end DyadicRank.StoredHead
