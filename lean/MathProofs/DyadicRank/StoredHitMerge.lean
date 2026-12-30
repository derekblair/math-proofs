import MathProofs.DyadicRank.StoredHitBatch

/-! Build the candidates bottom up. A single pair of scratch regions
is passed from the left child to the right child and then to the parent.
Only the retained names enter the next batch. -/
noncomputable section
namespace DyadicRank.StoredHit
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open StoredPivot (tree tree_spec mat bill batch)
variable {I J : Type} [LinearOrder I] [LinearOrder J]
variable {A b q c k r : ℕ} [Fact q.Prime] {m s : Bank}

def merge (A b q c k : ℕ) [Fact q.Prime] (R : I → Finset J) :
    ℕ → List I → Bank → Bank → Result I
  | 0, xs, m, s => compress A b q c k R xs.toFinset m s
  | d+1, xs, m, s =>
    let x := merge A b q c k R d (left xs) m s
    let y := merge A b q c k R d (right xs) x.mem x.buf
    let z := compress A b q c k R (x.names ∪ y.names) y.mem y.buf
    { z with fee := z.fee + (x.fee+y.fee) }

set_option maxHeartbeats 2000000 in
theorem merge_spec [Fintype J] (hq : q ≤ 2^b) (R : I → Finset J)
    (hr : 1 ≤ r) (hk : (mat (ZMod q) R).rank ≤ r)
    (d : ℕ) (xs : List I) (hd : xs.length ≤ 2^d)
    (h : Fits A b c k (2*r) m s) :
    let z := merge A b q c k R d xs m s
    z.names = (tree (ZMod q) R d xs).ids ∧
      Window c (c+2*r*(2*r*b)) m z.mem ∧ Window k (k+2*r*A) s z.buf ∧
      z.fee ≤ bill (ZMod q) R (tree (ZMod q) R d xs) * rate A b := by
  induction d generalizing xs m s with
  | zero =>
    have ht : xs.toFinset.card ≤ 2*r :=
      xs.toFinset_card_le.trans (by rw [pow_zero] at hd; omega)
    simpa only [merge,bill,tree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      using compress_spec hq R _ ht h
  | succ d ih =>
    rw [pow_succ] at hd
    have hl : (left xs).length ≤ 2^d := by simp only [left,List.length_take]; omega
    have hu : (right xs).length ≤ 2^d := by simp only [right,List.length_drop]; omega
    let x := merge A b q c k R d (left xs) m s
    let y := merge A b q c k R d (right xs) x.mem x.buf
    obtain ⟨ex,ux,vx,fx⟩ := ih _ hl h
    obtain ⟨ey,uy,vy,fy⟩ := ih _ hu (h.next ux vx)
    have ht : (x.names ∪ y.names).card ≤ 2*r := by
      rw [two_mul]
      apply (Finset.card_union_le _ _).trans
      exact Nat.add_le_add (ex ▸ ((tree_spec (ZMod q) R d (left xs)).2.1.trans hk))
        (ey ▸ ((tree_spec (ZMod q) R d (right xs)).2.1.trans hk))
    obtain ⟨ez,uz,vz,fz⟩ := compress_spec hq R _ ht ((h.next ux vx).next uy vy)
    refine ⟨ez.trans ?_,ux.trans (uy.trans uz),vx.trans (vy.trans vz),
      (Nat.add_le_add fz (Nat.add_le_add fx fy)).trans_eq ?_⟩
    · change x.names = _ at ex
      change y.names = _ at ey
      rw [ex,ey,tree]
    · change x.names = _ at ex
      change y.names = _ at ey
      simp only [ex,ey,bill,tree,List.map_cons,List.map_append,List.sum_cons,
        List.sum_append,add_mul]

end DyadicRank.StoredHit
