import MathProofs.DyadicRank.StoredQuotBlocks

/-! Every outgoing neighborhood is a chain in a strict partial order.
Different vertices can have the same immediate successor. -/
namespace DyadicRank.StoredChain
open Finset
open Route (Input)
open Sieve.Pinned (allowed)
variable {n : ℕ} {N : Input n} {x y : Fin n}

def Law (N : Input n) : Prop :=
  (∀ x, x ∉ N x) ∧
  (∀ x a y, a ∈ N x → y ∈ N a → y ∈ N x) ∧
  (∀ x a y, a ∈ N x → y ∈ N x → a ≠ y → y ∈ N a ∨ a ∈ N y)

theorem Law.missing (h : Law N) (hy : y ∉ N x) : allowed N x y = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨hx,he⟩ := (StoredQuot.common h.1 x y a).mp ha
  exact hy (h.2.1 x a y hx he)

theorem Law.inside (h : Law N) (hy : y ∈ N x) :
    insert y (N y).toFinset ⊆ (N x).toFinset := by
  intro a ha
  rw [mem_insert,List.mem_toFinset] at ha
  exact List.mem_toFinset.mpr (ha.elim (fun e => e.symm ▸ hy) (h.2.1 x y a hy))

theorem Law.interval (h : Law N) (hy : y ∈ N x) :
    allowed N x y = (N x).toFinset \ insert y (N y).toFinset := by
  ext a
  rw [StoredQuot.common h.1,mem_sdiff,List.mem_toFinset,mem_insert,List.mem_toFinset]
  constructor
  · rintro ⟨hx,ha⟩
    exact ⟨hx,fun e => e.elim (fun he => h.1 y (he ▸ ha))
      (fun he => h.1 y (h.2.1 y a y he ha))⟩
  · rintro ⟨hx,ha⟩
    exact ⟨hx,(h.2.2 x a y hx hy (fun e => ha (Or.inl e))).resolve_right
      (fun he => ha (Or.inr he))⟩

end DyadicRank.StoredChain
