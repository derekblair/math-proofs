import MathProofs.DyadicRank.GrowthRates
import MathProofs.DyadicRank.ForwardSpace

/-! Include overlap during growth, then count all padding during
the linked sweep. Keep the remaining arrays at their prior logical
charges. The two phases do not coexist. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Growth
open Route (Input)
open Linked (arcs scratchBits)
open Neighbor (storedBits indexBits collect)
open Packed (headWidth payloadBits)
open Cache.Slots.Deferred (cursorWidth)
variable {n p : ℕ} {N : Input n}

def buildLimit (N : Input n) :=
  indexBits n (3*arcs N) + n*cursorWidth n

def sweepLimit (N : Input n) (p : ℕ) :=
  indexBits n (2*arcs N) + (scratchBits n (min (arcs N) (walks N)) n +
    payloadBits n (walks N/p) (walks N))

def allowance (N : Input n) (p : ℕ) :=
  if p = 0 then Forward.allowance N p else max (buildLimit N) (sweepLimit N p)

theorem build_space (hp : 0 < p) {x : Fin n} {xs : List (Fin n)} {w : Writer n}
    {v : Neighbor.Writer n} (h : Matches w v) (hv : Neighbor.Pending (Forward.mirror N) (x::xs) v)
    (hx : x ∉ xs) (ys zs : List (Fin n)) (he : N x = ys ++ zs) :
    let r := ys.foldl (accept x) w.row
    w.dir.size*(2*headWidth n) + r.block.meter.peak*cursorWidth n +
      r.marks.size*cursorWidth n ≤ allowance N p := by
  have hr := row_prefix h hv hx ys zs he
  obtain ⟨hm,hd⟩ := Forward.prefix_sizes hv hx ys zs he
  have hk := hr.block.stats.overlap
  have hb := hr.block.bound
  have hl : (ys.foldl (accept x) w.row).block.meter.peak ≤ 3*arcs N := by omega
  simp only [h.dir,hv.dir,hr.stamps,hm,allowance,ite_eq_right hp.ne']
  exact le_trans (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _) _) (le_max_left (buildLimit N) _)

theorem stored_le (N : Input n) (hp : 0 < p) :
    storedBits (view (source N p)) ≤ indexBits n (2*arcs N) := by
  have h := (Forward.source_spec N hp.ne').1
  have hd : (view (source N p)).dir.size = n := by
    change (source N p).dir.size = n
    rw [(source_spec N p).dir,h.dir]
  have hc := (totals N p).2.2.1
  rw [length,ite_eq_right hp.ne'] at hc
  rw [storedBits,hd]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _

theorem sweep_space (N : Input n) (hp : 0 < p) (x : Fin n)
    {heads : Linked.Heads n} (hh : Linked.Blank n heads) :
    let a := view (source N p)
    let r := collect a x heads
    storedBits a + (scratchBits n r.nodes.size r.live.size + Forward.destination N p) ≤
      allowance N p := by
  have h := (Forward.source_spec N hp.ne').1
  have hi := stored_le N hp
  obtain ⟨hf,hm,_⟩ := Neighbor.collect_space h x hh
  rw [Forward.arcs_eq,Forward.walks_eq] at hm
  simp only [allowance,ite_eq_right hp.ne',collect_eq N hp.ne',Forward.destination_eq]
  refine le_trans ?_ (le_max_right _ (sweepLimit N p))
  exact Nat.add_le_add hi (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hm) _)
      (Nat.mul_le_mul_right _ hf.endpoints)) (Packed.payload_degree N hp))

theorem empty_space (N : Input n) :
    storedBits (view (source N 0)) + Forward.destination N 0 = allowance N 0 :=
  Forward.empty_space N

end DyadicRank.Sieve.Pinned.Discovery.Growth
