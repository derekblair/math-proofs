import MathProofs.DyadicRank.StoredReserveSweep
import MathProofs.DyadicRank.StoredArenaZeroBanks

/-! The list of extracts describes the contents exposed to the local
bank interface. Its endpoints are the words of the plan. Establish
the view identity for arbitrary data as well as for a cleared slab. -/
noncomputable section
namespace DyadicRank.StoredReserve
open StoredArena (chunks blanks start)
open StoredOrder (off)
open MomentPacked.Cursor (index index_eq)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {A k n i : ℕ} {ws : List ℕ} {d : Bank}

def views (d : Bank) (ps : List (Span A)) :=
  ps.map fun p => d.extract (index p.1) (index p.2)

theorem views_eq (d : Bank) (ha : k+ws.sum < 2^A) :
    views d (plan A ws (addr A k)).spans = chunks d k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    rw [List.sum_cons,← Nat.add_assoc] at ha
    have hk : k < 2^A := by omega
    have hw : k+w < 2^A := by omega
    rw [plan,Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.addAddr_eq,chunks]
    simp only [views,List.map_cons,index_eq hk,index_eq hw]
    exact congrArg (d.extract k (k+w) :: ·) (ih ha)

theorem view_at (d : Bank) (ha : k+ws.sum < 2^A) (hi : i < ws.length) :
    (views d (plan A ws (addr A k)).spans)[i]? =
      some (d.extract (start k ws i) (start k ws i+ws[i])) := by
  rw [views_eq d ha]
  exact StoredArena.chunk_at d k hi

theorem zero_chunk (hd : k+n ≤ d.size)
    (hz : ∀ j, k ≤ j → j < k+n → d[j]? = some off) :
    d.extract k (k+n) = Array.replicate n off := by
  apply Array.ext
  · rw [Array.size_extract_of_le hd,Array.size_replicate,Nat.add_sub_cancel_left]
  · intro j hj hr
    have hl : j < n := by simpa only [Array.size_replicate] using hr
    have he := hz (k+j) (Nat.le_add_right _ _) (by omega)
    rw [Array.getElem?_eq_getElem (by omega : k+j < d.size)] at he
    rw [Array.getElem_extract hj,Array.getElem_replicate hr]
    exact Option.some.inj he

theorem zero_chunks (hd : k+ws.sum ≤ d.size)
    (hz : ∀ j, k ≤ j → j < k+ws.sum → d[j]? = some off) :
    chunks d k ws = blanks ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    rw [List.sum_cons,← Nat.add_assoc] at hd hz
    have he := zero_chunk (by omega : k+w ≤ d.size)
      (fun j hj ht => hz j hj (by omega))
    change chunks d k (w::ws) = Array.replicate w off :: blanks ws
    rw [chunks,he,ih hd (fun j hj ht => hz j (by omega) ht)]

end DyadicRank.StoredReserve
