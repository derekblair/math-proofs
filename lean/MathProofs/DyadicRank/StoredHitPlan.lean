import MathProofs.DyadicRank.StoredHitFactor

/-! Rank-scaled space for both banks through a whole directed cut.
The charge for this part of the construction inherits the sparse tree
allowance, with a polynomial in the address and residue widths. -/
noncomputable section
namespace DyadicRank.StoredHit
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open StoredPivot (mat order order_length plan project room bill batch)
variable {I J : Type} [LinearOrder I] [LinearOrder J] [Fintype I]
variable {b q c k r : ℕ} [Fact q.Prime] {m s : Bank}

structure Output (I : Type) (q : ℕ) where
  names : Finset I
  coeff : Matrix I names (ZMod q)
  mem : Bank
  buf : Bank
  fee : ℕ

def build (b q c k r : ℕ) [Fact q.Prime] (R : I → Finset J) (m s : Bank) : Output I q :=
  let A := width b c k (2*r)
  let u := merge A b q c k R (Nat.clog 2 (Fintype.card I)) (order I) m s
  let z := finish A b q c k R u.names u.mem u.buf
  ⟨u.names,z.1,z.2.1,z.2.2.1,u.fee+z.2.2.2⟩

set_option maxHeartbeats 2200000 in
theorem build_spec [Fintype J] (hq : q ≤ 2^b) (R : I → Finset J)
    (hr : 1 ≤ r) (hk : (mat (ZMod q) R).rank ≤ r)
    (hm : c+2*r*(2*r*b) ≤ m.size) (hs : k+2*r*width b c k (2*r) ≤ s.size) :
    let A := width b c k (2*r)
    let z := build b q c k r R m s
    z.names = (plan (ZMod q) R).ids ∧ z.names.card ≤ r ∧
      z.coeff = project (ZMod q) R z.names ∧
      z.coeff * Pivot.rows (mat (ZMod q) R) z.names = mat (ZMod q) R ∧
      Window c (c+2*r*(2*r*b)) m z.mem ∧ Window k (k+2*r*A) s z.buf ∧
      z.fee ≤ StoredPivot.total (ZMod q) R * rate A b ∧
      z.fee ≤ (Nat.clog 2 (Fintype.card I)+2)*room R r Finset.univ * rate A b := by
  let A := width b c k (2*r)
  let d := Nat.clog 2 (Fintype.card I)
  let u := merge A b q c k R d (order I) m s
  let t := (plan (ZMod q) R).ids
  obtain ⟨ha,hc,he⟩ := width_spec b c k (2*r)
  have h : Fits A b c k (2*r) m s := ⟨ha,hm,hc,he,hs⟩
  have hd : (order I).length ≤ 2^d := by rw [order_length]; exact Nat.le_pow_clog (by decide) _
  obtain ⟨hu,wu,vu,fu⟩ := merge_spec hq R hr hk d _ hd h
  change u.names = t at hu
  obtain ⟨ht,hp⟩ := StoredPivot.factor (ZMod q) R
  have hl : u.names.card ≤ r := by rw [hu]; exact ht.trans hk
  obtain ⟨hz,wz,vz,fz⟩ := finish_spec hq R u.names (by omega) (h.next wu vu)
  refine ⟨hu,hl,hz,?_,wu.trans wz,vu.trans vz,(Nat.add_le_add fu fz).trans ?_,
    (Nat.add_le_add fu fz).trans ?_⟩
  · exact (congrArg (fun P => P * Pivot.rows (mat (ZMod q) R) u.names) hz).trans
      (by rw [hu]; exact hp)
  · rw [← add_mul,hu]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · have hb := StoredPivot.tree_bound (ZMod q) R hr hk d (order I) (Finset.sort_nodup _ _) hd
    rw [StoredPivot.ordered] at hb
    have hf := StoredPivot.batch_bound (ZMod q) R (s := Finset.univ)
      (Finset.subset_univ u.names) (by omega : u.names.card ≤ 2*r)
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ ((Nat.add_le_add hb hf).trans_eq
      (by change (d+1)*room R r Finset.univ + room R r Finset.univ =
            (d+2)*room R r Finset.univ
          ring))

end DyadicRank.StoredHit
