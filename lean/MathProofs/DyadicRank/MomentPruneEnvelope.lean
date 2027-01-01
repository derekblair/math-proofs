import MathProofs.DyadicRank.MomentPruneFilter
import MathProofs.DyadicRank.MomentTailSharp

/-! Exact worst walk count for prescribed masks on a loopless
directed host. Each orientation uses the corresponding union of
two rectangles, so a neighbor is counted at most once. -/
noncomputable section
namespace DyadicRank.MomentPrune
open Finset Route Sieve.Pinned
open MomentTail (complete)
variable {n : ℕ}

def block (A B : Finset (Fin n)) (a : Fin n) := A.filter fun _ => a ∈ B

def incoming (s : Masks n) (a : Fin n) :=
  (block s.src s.mid a ∪ block s.mid s.dst a).erase a

def outgoing (s : Masks n) (a : Fin n) :=
  (block s.mid s.src a ∪ block s.dst s.mid a).erase a

theorem mem_incoming (s : Masks n) (x a : Fin n) :
    x ∈ incoming s a ↔ x ≠ a ∧ keep s x a = true := by
  simp only [incoming,block,mem_erase,mem_union,mem_filter,keep_iff]

theorem mem_outgoing (s : Masks n) (a y : Fin n) :
    y ∈ outgoing s a ↔ y ≠ a ∧ keep s a y = true := by
  simp only [outgoing,block,mem_erase,mem_union,mem_filter,keep_iff,and_comm]

def envelope (s : Masks n) :=
  ∑ a, (incoming s a).card * (outgoing s a).card

theorem walks_envelope (s : Masks n) (N : Input n) (hn : ∀ x, x ∉ N x) :
    walks (prune s N) ≤ envelope s := by
  unfold walks envelope
  refine sum_le_sum fun a _ => Nat.mul_le_mul (card_le_card ?_) (card_le_card ?_)
  · intro x hx
    obtain ⟨he,hk⟩ := (mem_prune _ _ _ _).mp (mem_filter.mp hx).2
    exact (mem_incoming _ _ _).mpr ⟨by rintro rfl; exact hn _ he,hk⟩
  · intro y hy
    obtain ⟨he,hk⟩ := (mem_prune _ _ _ _).mp (List.mem_toFinset.mp hy)
    exact (mem_outgoing _ _ _).mpr ⟨by rintro rfl; exact hn _ he,hk⟩

theorem complete_envelope (s : Masks n) :
    walks (prune s (complete n)) = envelope s := by
  have hi (a : Fin n) : sources (prune s (complete n)) a = incoming s a := by
    ext x
    simp only [sources,mem_filter,mem_univ,true_and,mem_prune,complete,mem_toList,
      mem_erase,and_true,mem_incoming,ne_comm]
  have ho (a : Fin n) : (prune s (complete n) a).toFinset = outgoing s a := by
    ext y
    simp only [List.mem_toFinset,mem_prune,complete,mem_toList,mem_erase,mem_univ,
      and_true,mem_outgoing]
  simp only [walks,envelope,hi,ho]

end DyadicRank.MomentPrune
