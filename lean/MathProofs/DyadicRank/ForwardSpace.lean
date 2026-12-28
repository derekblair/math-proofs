import MathProofs.DyadicRank.ForwardPrefix
import MathProofs.DyadicRank.ForwardLoad
import MathProofs.DyadicRank.NeighborSpace

/-! Reserve by the distinct arcs and walks alone. Even the last
raw symbol needs no payload slot beyond the index and stamp table. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Forward
open Route (Input)
open Neighbor (storedBits indexBits collect)
open Linked (arcs scratchBits)
open Packed (payloadBits headWidth imageCount)
open Cache.Slots.Deferred (cursorWidth)
variable {n p : ℕ} {N : Input n}

def destination (N : Input n) (p : ℕ) :=
  let z := (load N p).1.table
  payloadBits n z.headers.size z.images.size

theorem destination_eq (N : Input n) (p : ℕ) :
    destination N p = payloadBits n (eligible N p).card (imageCount N p) := by
  have ha := (loaded N p).1
  have h := covers N p
  simp only [destination,ha.jobs,ha.used,h.count,Packed.contents_eq h]

def allowance (N : Input n) (p : ℕ) :=
  if p = 0 then payloadBits n (eligible N p).card 0 else
    indexBits n (arcs N) + (scratchBits n (min (arcs N) (walks N)) n +
      payloadBits n (walks N/p) (walks N))

theorem empty_space (N : Input n) :
    storedBits (source N 0).1 + destination N 0 = allowance N 0 := by
  rw [destination_eq]
  simp [source,storedBits,allowance,imageCount]

theorem build_space (hp : 0 < p) {x : Fin n} {xs : List (Fin n)} {w : Neighbor.Writer n}
    (h : Neighbor.Pending (mirror N) (x::xs) w) (hx : x ∉ xs)
    (ys zs : List (Fin n)) (he : N x = ys ++ zs) :
    let b := ys.foldl (accept x) (w.buf,w.raw)
    w.dir.size*(2*headWidth n) + b.1.data.size*cursorWidth n +
      b.1.marks.size*cursorWidth n ≤ allowance N p := by
  obtain ⟨hm,hd⟩ := prefix_sizes h hx ys zs he
  simp only [h.dir,hm,allowance,ite_eq_right hp.ne']
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _)
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

theorem sweep_space (N : Input n) (hp : 0 < p) (x : Fin n)
    {heads : Linked.Heads n} (hh : Linked.Blank n heads) :
    let a := (source N p).1
    let r := collect a x heads
    storedBits a + (scratchBits n r.nodes.size r.live.size + destination N p) ≤
      allowance N p := by
  have h := (source_spec N hp.ne').1
  obtain ⟨hf,hm,_⟩ := Neighbor.collect_space h x hh
  rw [arcs_eq,walks_eq] at hm
  simp only [allowance,ite_eq_right hp.ne',h.bits,arcs_eq,destination_eq]
  exact Nat.add_le_add_left (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hm) _)
      (Nat.mul_le_mul_right _ hf.endpoints)) (Packed.payload_degree N hp)) _

theorem allowance_le (N : Input n) (p R : ℕ) :
    allowance N p ≤ Neighbor.allowance N p R := by
  by_cases hp : p = 0
  · simp only [allowance,Neighbor.allowance,ite_eq_left hp,le_refl]
  have hd := Linked.arcs_le N
  have hs : scratchBits n (min (arcs N) (walks N)) n ≤ Linked.scratchLimit N := by
    calc
      _ ≤ scratchBits n (min (rawCount N) (walks N)) n :=
        Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (min_le_min hd le_rfl)) _) _
      _ = _ := by unfold scratchBits Linked.scratchLimit; ring
  simp only [allowance,Neighbor.allowance,ite_eq_right hp]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _)
    ((Nat.add_le_add_right hs _).trans (le_max_right _ _))

end DyadicRank.Sieve.Pinned.Discovery.Forward
