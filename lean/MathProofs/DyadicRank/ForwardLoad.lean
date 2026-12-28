import MathProofs.DyadicRank.ForwardPeak
import MathProofs.DyadicRank.ForwardRates

/-! No instruction, slope or stack width is needed during discovery.
Only the length of the current row and its running maximum are metered. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Forward
open Route (Input)
open Neighbor (sweep close emptyFee)
open Packed (emptyBuilder write write_empty high imageCount packCost contents_eq)
variable {n p : ℕ}

/-- A specification of order. The sweep never constructs this list. -/
def order (N : Input n) (p : ℕ) := (discover (mirror N) p).1

theorem covers (N : Input n) (p : ℕ) : Covers N p (order N p) := by
  have h := discover_spec (mirror N) p
  refine ⟨h.unique,h.support.trans (eligible_eq N p),?_⟩
  intro j hj
  simpa only [allowed_eq] using h.data j hj

/-- Both compact and padded indices pay by live keys. -/
def bill (p raw live : ℕ) (r : Neighbor.Run n (width n)) :=
  let w := close r
  let fee := if p = 0 then emptyFee n else
    cost n p raw live r.visits r.pushes r.touches
      w.table.images.size w.table.headers.size
  (w,fee)

def load (N : Input n) (p : ℕ) :=
  let a := source N p
  bill p a.2 a.1.data.size (sweep a.1 p 0 1 (emptyBuilder n (width n)))

theorem load_spec (N : Input n) (p : ℕ) :
    load N p = (write 0 1 (order N p) (emptyBuilder n (width n)),price N p) := by
  let a := source N p
  let w := emptyBuilder n (width n)
  let r := sweep a.1 p 0 1 w
  let z := write 0 1 (order N p) w
  have ha : p ≠ 0 → Neighbor.Installed (mirror N) a.1 := fun hp => (source_spec N hp).1
  obtain ⟨hw,hv,hc,ht⟩ := Neighbor.sweep_spec 0 1 w ha
  have hz : close r = z := hw
  change (close r,if p = 0 then emptyFee n else
    cost n p a.2 a.1.data.size r.visits r.pushes r.touches
      (close r).table.images.size (close r).table.headers.size) = (z,price N p)
  rw [hz,price]
  by_cases hp : p = 0
  · rw [ite_eq_left hp,ite_eq_left hp]
  have hm : a.2 = rawCount N := (source_spec N hp).2
  have hd : a.1.data.size = Linked.arcs N := (ha hp).data.trans (arcs_eq N)
  have h := covers N p
  have htble := (write_empty h 0 1 (width n) (high_fit h)).1
  have hu : z.table.images.size = imageCount N p := htble.used.trans (contents_eq h)
  have he : z.table.headers.size = (eligible N p).card := htble.jobs.trans h.count
  simp only [host,ite_eq_right hp,events_total,walks_eq,nodes_eq,touches_eq] at hv hc ht
  rw [ite_eq_right hp,ite_eq_right hp,hm,hd,hu,he,hv,hc,ht]

theorem loaded (N : Input n) (p : ℕ) :
    let a := load N p
    Packed.Holds a.1.table (order N p) ∧ a.1.peak.val = high 0 1 (order N p) ∧
      a.1.fee = packCost n (width n) (eligible N p).card (imageCount N p) ∧
      a.2 = price N p := by
  have h := covers N p
  obtain ⟨ha,_,_,hp,hc⟩ := write_empty h 0 1 (width n) (high_fit h)
  rw [load_spec]
  exact ⟨ha,hp,hc,rfl⟩

theorem packing_gap (n p e u : ℕ) :
    packCost n (width n) e u + (stackWidth n p - width n)*(u+2*e) =
      packCost n (stackWidth n p) e u := by
  have hd : n+1 ≤ depthLimit n p :=
    Nat.le_mul_of_pos_right _ (show 0 < coefficient p by unfold coefficient; omega)
  have hw : width n ≤ stackWidth n p := Nat.clog_mono_right 2 (Nat.succ_le_succ hd)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hw
  rw [hk,Nat.add_sub_cancel_left]
  unfold packCost Packed.imageRate Packed.jobRate
  ring

end DyadicRank.Sieve.Pinned.Discovery.Forward
