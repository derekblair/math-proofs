import MathProofs.DyadicRank.MomentRediscoverPower

/-! Only the survivors have to cross. All rank and shattering
hypotheses apply to the original cut, before the weights are read. -/
noncomputable section
namespace DyadicRank.MomentRediscover
open Finset
open MomentObstruction (alphabet)
open MomentTrace (VC count_vc bound_le)
open MomentPrune (Masks prune)
open MomentTwin (Undirected)
open Route (Input)
open Sieve.Pinned (sources)
variable {n r v p : ℕ} {N G : Input n} {L T : Finset (Fin n)}

def Across (G : Input n) (L T : Finset (Fin n)) :=
  ∀ x, (x ∈ L ∧ (G x).toFinset ⊆ T ∧ sources G x ⊆ T) ∨
       (x ∈ T ∧ (G x).toFinset ⊆ L ∧ sources G x ⊆ L)

theorem Across.outgoing (h : Across G L T) : Visible N G (alphabet N L T) := by
  intro x
  right
  rcases h x with ⟨hx,hu,_⟩|⟨hx,hu,_⟩
  · exact ⟨T,hu,mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hx))⟩
  · exact ⟨L,hu,mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hx))⟩

theorem Across.incoming {s : Masks n} (h : Across (prune s N) L T) (hu : Undirected N) :
    Visible N (prune (reverseMasks s) N) (alphabet N L T) := by
  intro x
  right
  rw [← columns hu s x]
  rcases h x with ⟨hx,_,hy⟩|⟨hx,_,hy⟩
  · exact ⟨T,hy,mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hx))⟩
  · exact ⟨L,hy,mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hx))⟩

theorem cut_count (hr : 1 ≤ r) (hl : (cut (Sparse.host N) L T).rank ≤ r)
    (hv : VC (MomentTrace.rows N L T) v) : (MomentTrace.rows N L T).card ≤ 2^v*r^v := by
  refine ((count_vc N L T hl hv).trans (bound_le r v)).trans ?_
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

def coefficient (v : ℕ) := (3*(2^v+2^v)+1)^2

theorem cut_price (e : ℕ) (hr : 1 ≤ r) (hv : 10*v + p/2 ≤ 5*p)
    {s : Masks n} (h : Undirected N) (ha : Across (prune s N) L T)
    (hl : (cut (Sparse.host N) L T).rank ≤ r) (hb : (cut (Sparse.host N) T L).rank ≤ r)
    (hx : VC (MomentTrace.rows N L T) v) (hy : VC (MomentTrace.rows N T L) v) :
    (panel (prune s N)).volume ≤ coefficient v * MomentLocal.quota n e r p := by
  have he : (alphabet N L T).card ≤ (2^v+2^v)*r^v+1 := by
    rw [Nat.add_mul]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_union_le _ _).trans
      (Nat.add_le_add (cut_count hr hl hx) (cut_count hr hb hy))))
  exact trace_price (c := 2^v+2^v) (A := alphabet N L T) e hr hv h
    (mem_insert_self _ _) he ha.outgoing (ha.incoming h)

end DyadicRank.MomentRediscover
