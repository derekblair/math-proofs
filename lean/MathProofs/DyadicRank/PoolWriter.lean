import MathProofs.DyadicRank.PoolClaim
import MathProofs.DyadicRank.PoolWindow
import MathProofs.DyadicRank.ReservationLoad

/-! Start the existing writer at the two saved tops. The image
ends in the new directory are absolute, even for empty chains. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Pool
open Route (Input)
open Packed (directory directory_length contents contents_eq imageCount high)
open Reservation (Writer measure request replayFrom)
open Scratch (padded)
variable {n p : ℕ} {N : Input n} {a : Store n}

theorem request_eq (N : Input n) (p : ℕ) :
    (request N p).heads.val = (eligible N p).card ∧ (request N p).data.val = imageCount N p :=
  ⟨(Reservation.measure_spec N p).2.1,(Reservation.measure_spec N p).2.2.1⟩

theorem room_iff (a : Store n) (N : Input n) (p : ℕ) :
    Room a (request N p) ↔ a.top.heads.val+(eligible N p).card ≤ a.mem.headers.size ∧
      a.top.data.val+imageCount N p ≤ a.mem.images.size := by
  rw [Room,(request_eq N p).1,(request_eq N p).2]

def start (a : Store n) : Writer n :=
  ⟨⟨a.mem.headers,a.top.heads⟩,⟨a.mem.images,a.top.data⟩,Arena.narrow _ 0⟩

def fill (a : Store n) (N : Input n) (p : ℕ) :=
  replayFrom (padded N p) p (measure (padded N p) p).1 (start a)

structure Placed (a : Store n) (w : Writer n) (js : List (Job n)) : Prop where
  heads : Window a.mem.headers w.heads.data a.top.heads (directory a.top.data.val js)
  data : Window a.mem.images w.data.data a.top.data (contents js)
  stop : w.heads.pos.val = a.top.heads.val+js.length
  last : w.data.pos.val = a.top.data.val+(contents js).length
  peak : w.peak.val = high 0 1 js

theorem fill_spec (ha : Valid a) (hr : Room a (request N p)) :
    Placed a (fill a N p) (Forward.order N p) := by
  obtain ⟨hs,hh⟩ := open_prefix ha.heads ha.left
  obtain ⟨xs,hx⟩ := open_prefix ha.data ha.right
  have eh : hs.length = a.top.heads.val := hh.cursor.symm
  have ex : xs.length = a.top.data.val := hx.cursor.symm
  let banks : Reservation.Banks n := ⟨a.mem,ha.heads,ha.data⟩
  have hc := Forward.covers N p
  obtain ⟨he,hu⟩ := (room_iff a N p).mp hr
  obtain ⟨ht,hd,hv⟩ := Reservation.write_spec (a := banks) (hs := hs) (xs := xs)
    (Forward.order N p) (start a) hh hx
    (by rw [eh,hc.count]; exact he) (by rw [ex,contents_eq hc]; exact hu) (Forward.high_fit hc)
  rw [ex] at ht
  obtain ⟨wh,sh⟩ := window hh ht
  obtain ⟨wd,sd⟩ := window hx hd
  have hz : (start a).peak.val = 0 := Arena.narrow_ok _ _ (by positivity)
  rw [fill,Reservation.replayFrom_eq]
  exact ⟨wh,wd,sh.trans (by rw [directory_length]),sd,
    hv.trans (by rw [hz,max_eq_right (Nat.zero_le _)])⟩

theorem fill_ends (ha : Valid a) (hr : Room a (request N p)) :
    let z := (claim a (request N p)).2.1
    let w := fill a N p
    w.heads.pos = z.heads ∧ w.data.pos = z.data := by
  have hw := fill_spec ha hr
  have hc := Forward.covers N p
  obtain ⟨he,hu⟩ := claim_ends ha hr
  obtain ⟨hh,hd⟩ := request_eq N p
  dsimp only
  exact ⟨Fin.ext (by rw [hw.stop,hc.count,he,hh]),Fin.ext (by rw [hw.last,contents_eq hc,hu,hd])⟩

end DyadicRank.Sieve.Pinned.Discovery.Pool
