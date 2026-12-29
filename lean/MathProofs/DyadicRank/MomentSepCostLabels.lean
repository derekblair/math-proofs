import MathProofs.DyadicRank.MomentSepCostSide

/-! A witnessing diagonal can be chosen separately for each
bound. Only the dictionary keys see the extra diagonal bits.
The degrees in the ticket counts are those of the raw support. -/
noncomputable section
namespace DyadicRank.MomentSep
open Finset
open MomentDensity (degree)
open MomentDuo (batchSize)
open MomentFusion (plan)
open MomentTicket (incoming)
open MomentTwin (Undirected augment canonical canonical_valid)
open Route (Input)
open Sieve.Pinned (sources)
variable {n d : ℕ} {N : Input n} {D : Fin n → Bool} {a : Fin n}
  {A : Finset (Finset (Fin n))}

theorem augmented_counts (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hr : ∀ x, x ∈ augment N D a → (augment N D x).toFinset ∈ A) :
    (incoming (plan N) N a).card ≤ A.card ∧ (MomentTicket.outgoing (plan N) N a).card ≤ A.card := by
  let B := augment N D
  have hb : Undirected B := hu.aug D
  have ht : (N a).toFinset ⊆ (B a).toFinset := by
    intro x hx
    have he := List.mem_toFinset.mp hx
    unfold B augment
    split <;> simp [he]
  have hs : sources N a ⊆ sources B a := by rw [hu.column,hb.column]; exact ht
  obtain ⟨hl,hh⟩ := MomentTicket.mixed_counts (D := D) hu hn (canonical_valid B) a
  refine ⟨hl.trans ((MomentDuo.image_le hs (canonical B).left).trans ?_),
    hh.trans ((MomentDuo.image_le ht (canonical B).right).trans ?_)⟩
  · exact MomentTicket.incoming_le (N := B) (a := a) (A := A)
      (fun x hx => hr x ((hb x a).mp hx))
  · refine MomentTicket.outgoing_le (N := B) (a := a) (A := A) ?_
    intro x hx
    rw [hb.column]
    exact hr x hx

theorem augmented_batch (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hr : ∀ x, x ∈ augment N D a → (augment N D x).toFinset ∈ A)
    (ha : A.card ≤ d) : batchSize N a ≤ 3*d*degree N a := by
  obtain ⟨hl,ht⟩ := augmented_counts hu hn hr
  have hx : (incoming (plan N) N a).card ≤ (sources N a).card := card_image_le
  refine (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hx (ht.trans ha))
    (Nat.mul_le_mul_left (sources N a).card (ht.trans ha)))
      (Nat.mul_le_mul_left (degree N a) (hl.trans ha))).trans_eq ?_
  rw [hu.column,degree]
  ring

end DyadicRank.MomentSep
