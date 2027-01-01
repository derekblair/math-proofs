import MathProofs.DyadicRank.StoredTransitIssue

/-! This supplier takes a host and order. At every admissible prime
the metered plan selects exactly the builder used here. The identity
does not price access to host data or generation of every operand. -/
noncomputable section
namespace DyadicRank.StoredTransit
open StoredJet (Program)
open StoredLayer (share)
open StoredPad (hostList)
open StoredNet (builder coefficient)
open MomentLocal (quota)
open Radix.PrimeTape (Entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p b r : ℕ} {N : Route.Input n}

def limit (N : Route.Input n) (p b r : ℕ) :=
  quota n (Arena.entries N) r p * coefficient n p b

def Validated (N : Route.Input n) (p b r : ℕ) (q : Entry) (x y : Bank)
    (v : Output (limit N p b r)) :=
  ∃ Q : Program n p, StoredPhysical.Valid N (limit N p b r) q.val Q ∧ Correct Q x y v

set_option maxHeartbeats 2400000 in
def field (o : Order (Fin n)) (h : 0 < n) (hn : ∀ i, i ∉ N i) (hp : 3 ≤ p)
    (hr : 1 ≤ r) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (q : Entry) (hq : q.val ≤ 2^b) (ho : (16 : ZMod q.val) ≠ 0)
    (x y : Bank) (hy : StoredBatch.Packed.space n p b (limit N p b r) ≤ y.size) :
    {v : Output (limit N p b r) // Validated N p b r q x y v} := by
  let a : Fin n := ⟨0,h⟩
  let P := builder (n+n) p b (StoredPad.order o) (hostList N a) q
  let J := share p (limit N p b r)
  let s := StoredCoeff.field (StoredPad.order o) (hostList N a) p J q hq ho y
  have he := StoredCoeff.field_eq (StoredPad.order o) (hostList N a) p J q hq ho y
  have hv : StoredPhysical.Valid N (limit N p b r) q.val (StoredPad.reduce a P) := by
    have ht := (StoredNet.generate_spec o hn hr hp ha q hq ho).1
    rw [StoredNet.family_eq,StoredPad.family,dite_eq_left h] at ht
    exact ht
  have hb : 1 ≤ b := by
    have ht := q.property.two_le.trans hq
    cases b with
    | zero => exact False.elim (by norm_num at ht)
    | succ b => exact Nat.succ_pos _
  let z := issue a P hp hb hv.2.2.1 hv.2.2.2 x y hy s.1.1 he.1 s.1.2 s.2 he.2.1 he.2.2
  exact ⟨z.val,_,hv,z.property⟩

end DyadicRank.StoredTransit
