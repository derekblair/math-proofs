import MathProofs.DyadicRank.StoredRetainedController

/-! The field program and version table do not depend on the weights.
Only the allocation bound uses the rank estimate. The graph and order views
must agree with the packed file used by the factor pass. -/
noncomputable section
namespace DyadicRank.StoredRetained
open StoredBit
open StoredBit.FastLoop.Pivot (pos)
open StoredBit.FastLoop.Pivot.Access.Machine.Archive (plan perm)
open StoredBit.FastLoop.Pivot.Access.Machine.Lookup (Packed)
open StoredBit.FastLoop.Pivot.Access.Machine.Emit (serial)
open StoredBit.FastLoop.Pivot.Access.Machine.Label (source)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredPad (hostList order)
open MomentLocal (quota)
open StoredNet (allowance)
open StoredBit.FastLoop.Pivot.Access.Machine.Archive (Fits)
open StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained (generate generate_spec budget)

structure Input (n : ℕ) where
  G : Route.Input n
  o : Order (Fin n)
  a : Fin n
  e : ℕ
  base : ℕ
  w : ℕ
  bank : Bank

namespace Input
variable {n p q b r : ℕ} (x : Input n)

structure Valid (r b : ℕ) : Prop where
  entries : Arena.entries x.G = x.e
  fits : Fits (plan n x.e x.base x.w) (2^b)
  positive : 1 ≤ r
  loopless : ∀ i, i ∉ x.G i
  rank : DyadicRank.bounded (Sparse.host x.G) r (depth x.o) x.o.vertices
  rows : Packed x.base x.w x.bank (serial (source x.G) (List.range n))
  permuted : Packed (perm n x.e x.base x.w) x.w x.bank (pos x.o.vertices)
  room : (plan n x.e x.base x.w).stop r ≤ x.bank.size

def front (q : ℕ) := generate n x.e x.a.val q x.base x.w x.bank

def compile (p b q : ℕ) [Fact q.Prime] :=
  emit p b (order x.o) (hostList x.G x.a) ((x.front q).data.store q (order x.o))

def limit (r p b : ℕ) := 4*quota n x.e r p * allowance (n+n) p b

def capacity (r p b : ℕ) := Lower.room p n (x.limit r p b)

variable [Fact q.Prime]

set_option maxHeartbeats 1500000 in
theorem compile_spec (h : x.Valid r b) (hp : 3 ≤ p) (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0)
    (z : Pattern.Weight p n) :
    let P := x.compile p b q
    let c := Lower.plan q x.a P
    (x.front q).probes ≤ budget n x.e x.base x.w r ∧
      P.code.length ≤ x.limit r p b ∧ P.k+1 ≤ x.limit r p b ∧
      StoredLift.supplied c ∧ StoredLift.grouped c x.G z ∧
      Stream.cursor (c.body ++ StoredLift.blank c) ≤ x.capacity r p b := by
  have f : Fits (plan n x.e x.base x.w) q :=
    ⟨h.fits.wide,h.fits.count,h.fits.hits,hq.trans h.fits.prime,h.fits.keys,h.fits.addresses⟩
  obtain ⟨t,ht⟩ := generate_spec x.a h.entries f h.positive h.loopless h.rank h.rows h.permuted h.room
  obtain ⟨_,_,hl,hk⟩ := emitted hq ho h.positive hp (order x.o) (hostList x.G x.a) _
    t.holds t.fits
  have hu := StoredPad.quota_le x.G x.a h.positive hp
  rw [h.entries] at hu
  have hw := Nat.mul_le_mul_right (allowance (n+n) p b) hu
  exact ⟨ht,hl.trans hw,hk.trans hw,Lower.supplied_plan ..,
    lowered hq ho h.positive hp t.holds t.fits z,
    (Lower.plan_size q x.a (x.compile p b q)).1.trans_le (Lower.room_mono (hl.trans hw))⟩

end Input
end DyadicRank.StoredRetained
