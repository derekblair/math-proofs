import MathProofs.DyadicRank.NeighborLoad

/-! Reservations for the two phases. Stamp and raw arrays can be
retired before the first linked bin is opened. The second phase
includes space for the full destination even on its first source. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Neighbor
open Route (Input)
open Cache.Slots.Deferred (cursorWidth)
open Linked (arcs arcs_le scratchBits scratchLimit Blank)
open Packed (headWidth payloadBits imageCount)
variable {n p R : ℕ} {N : Input n}

def indexBits (n d : ℕ) := n*(2*headWidth n)+d*cursorWidth n

def storedBits (a : Index n) := a.dir.size*(2*headWidth n)+a.data.size*cursorWidth n

theorem Installed.bits {a : Index n} (h : Installed N a) :
    storedBits a = indexBits n (arcs N) := by rw [storedBits,h.dir,h.data,indexBits]

def rawLimit (N : Input n) (R : ℕ) := min (rawCount N) (2^R-1)

def allowance (N : Input n) (p R : ℕ) :=
  if p = 0 then payloadBits n (eligible N p).card 0 else
    indexBits n (rawCount N) +
      max ((n+rawLimit N R)*cursorWidth n)
        (scratchLimit N + payloadBits n (walks N/p) (walks N))

theorem index_le {a : Index n} (h : Installed N a) :
    storedBits a ≤ indexBits n (rawCount N) := by
  rw [h.bits]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (arcs_le N)) _

theorem spool_le (hr : FitsInput N R) (x : Fin n) :
    (spool R (N x)).data.size ≤ rawLimit N R := by
  rw [(spool_spec (N x) (hr x)).2.2]
  exact le_min (raw_le N x) (by have := hr x; omega)

/-- Reserve the entire final index even while processing the first
raw row. The mark for an unseen vertex is n, which also fits. -/
theorem build_space (hp : 0 < p) (hr : FitsInput N R) (x : Fin n) :
    storedBits (build R N).1 + (n+(spool R (N x)).data.size)*cursorWidth n ≤
      allowance N p R := by
  rw [allowance,ite_eq_right hp.ne']
  exact Nat.add_le_add (index_le (build_spec hr).1)
    ((Nat.mul_le_mul_right _ (Nat.add_le_add_left (spool_le hr x) n)).trans (le_max_left _ _))

def destination (R : ℕ) (N : Input n) (p : ℕ) :=
  let z := (load R N (Template.program p)).1.table
  payloadBits n z.headers.size z.images.size

theorem destination_eq (p : ℕ) (hr : p ≠ 0 → FitsInput N R) :
    destination R N p = payloadBits n (eligible N p).card (imageCount N p) := by
  have h := (Packed.packJobs_spec (discover_spec N p)).1
  simp only [destination,load_spec p hr,h.jobs,h.used,(discover_spec N p).count,
    Packed.contents_eq (discover_spec N p)]

theorem empty_space (N : Input n) (R : ℕ) :
    storedBits (source R N 0).1 + destination R N 0 = allowance N 0 R := by
  rw [destination_eq 0 (fun h => (h rfl).elim)]
  simp [source,storedBits,allowance,imageCount]

theorem sweep_space (hp : 0 < p) (hr : FitsInput N R) (x : Fin n)
    {heads : Linked.Heads n} (hh : Blank n heads) :
    let a := (source R N p).1
    let r := collect a x heads
    storedBits a + (scratchBits n r.nodes.size r.live.size + destination R N p) ≤
      allowance N p R := by
  have h := (source_spec hp.ne' hr).1
  have hd := (destination_eq p (fun _ => hr)).trans_le (Packed.payload_degree N hp)
  rw [allowance,ite_eq_right hp.ne']
  exact Nat.add_le_add (index_le h)
    ((Nat.add_le_add (collect_space h x hh).2.2 hd).trans (le_max_right _ _))

end DyadicRank.Sieve.Pinned.Discovery.Neighbor
