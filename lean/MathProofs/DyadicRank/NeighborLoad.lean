import MathProofs.DyadicRank.NeighborRates

/-! The preparation branch is outside the source loop. Only the
closed builder and one price pass to the solver. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Neighbor
open Route (Input)
open Packed (packJobs emptyBuilder packJobs_spec contents_eq)
open Template (Block program slope)
variable {n p R : ℕ} {N : Input n}

def source (R : ℕ) (N : Input n) (p : ℕ) : Index n × ℕ :=
  if p = 0 then (⟨#[],#[]⟩,0) else build R N

def load (R : ℕ) (N : Input n) (code : List (Block p)) :=
  let a := source R N p
  let r := sweep a.1 p code.length (slope code) (emptyBuilder n (stackWidth n p))
  let w := close r
  let fee := if p = 0 then emptyFee n else
    cost n p R a.2 a.1.data.size r.visits r.pushes r.touches
      w.table.images.size w.table.headers.size
  (w,fee)

theorem source_spec (hp : p ≠ 0) (hr : FitsInput N R) :
    Installed N (source R N p).1 ∧ (source R N p).2 = rawCount N := by
  rw [source,ite_eq_right hp]
  exact build_spec hr

theorem load_spec (p : ℕ) (hr : p ≠ 0 → FitsInput N R) :
    load R N (program p) = (packJobs (program p) (discover N p).1,price N p R) := by
  let a := source R N p
  let code := program p
  let w := emptyBuilder n (stackWidth n p)
  let r := sweep a.1 p code.length (slope code) w
  let z := packJobs code (discover N p).1
  have ha : p ≠ 0 → Installed N a.1 := fun hp => (source_spec hp (hr hp)).1
  obtain ⟨hw,hv,hc,ht⟩ := sweep_spec code.length (slope code) w ha
  have hz : close r = z := hw
  change (close r,if p = 0 then emptyFee n else
    cost n p R a.2 a.1.data.size r.visits r.pushes r.touches
      (close r).table.images.size (close r).table.headers.size) = (z,_)
  rw [hz,price]
  by_cases hp : p = 0
  · rw [ite_eq_left hp,ite_eq_left hp]
  have hm : a.2 = rawCount N := (source_spec hp (hr hp)).2
  have hd : a.1.data.size = Linked.arcs N := (ha hp).data
  have h := (packJobs_spec (discover_spec N p)).1
  have hu : z.table.images.size = Packed.imageCount N p := h.used.trans (contents_eq (discover_spec N p))
  have he : z.table.headers.size = (eligible N p).card := h.jobs.trans (discover_spec N p).count
  simp only [host,ite_eq_right hp,events_total] at hv hc ht
  rw [ite_eq_right hp,ite_eq_right hp,hm,hd,hu,he,hv,hc,ht]

theorem load_total (N : Input n) (p : ℕ) :
    let R := Cache.Slots.Deferred.cursorWidth (rawCount N)
    load R N (program p) = (packJobs (program p) (discover N p).1,price N p R) :=
  load_spec p (fun _ => fits_total N)

end DyadicRank.Sieve.Pinned.Discovery.Neighbor
