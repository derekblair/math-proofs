import MathProofs.DyadicRank.PoolWriter
import MathProofs.DyadicRank.ReservationRead

/-! Hold two disjoint suffix intervals until the reader finishes.
A release changes the tops alone. The next call sees the old
prefixes and arbitrary dirty words in the remaining space. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Pool
open Route (Input)
open Reservation (Lengths Writer request)
open Packed (headWidth dataWidth)
variable {n p : ℕ} {N : Input n} {a : Store n}

structure Lease (n : ℕ) where
  bank : Store n
  base : Lengths n
  count : Lengths n
  peak : Arena.Word (Forward.width n)
  charge : ℕ

def release (l : Lease n) : Store n := ⟨l.bank.mem,l.base⟩

/-- The old capacity comparisons in the bill pay for one of
three pointer copies. The other two copies and the full checked
claim are added here. -/
def makeLease (a : Store n) (t : Lengths n × ℕ) (k : Lengths n) (w : Writer n) : Lease n :=
  ⟨⟨Reservation.table w,t.1⟩,a.top,k,w.peak,t.2+2*(headWidth n+dataWidth n)⟩

def load (a : Store n) (N : Input n) (p : ℕ) :=
  Reservation.stage N p (claim a) (fun _ => start a) (makeLease a)

def issued (a : Store n) (N : Input n) (p : ℕ) :=
  makeLease a (claim a (request N p)).2 (request N p) (fill a N p)

theorem load_eq (ha : Valid a) (hr : Room a (request N p)) :
    load a N p = some (issued a N p,Forward.price N p,
      Growth.surcharge N p + Scratch.surcharge N p + Reservation.surcharge N p) := by
  simp only [load,Reservation.stage_eq,ite_eq_left ((claim_iff ha _).mpr hr),issued,fill]

theorem load_none_iff (ha : Valid a) (N : Input n) (p : ℕ) :
    load a N p = none ↔ ¬ Room a (request N p) := by
  by_cases h : Room a (request N p)
  · simp [load_eq ha h,h]
  · have hf := mt (claim_iff ha (request N p)).mp h
    exact ⟨fun _ => h,fun _ => by simp only [load,Reservation.stage_eq,ite_eq_right hf]⟩

theorem issued_valid (ha : Valid a) (hr : Room a (request N p)) :
    Valid (issued a N p).bank := by
  have hw := fill_spec ha hr
  obtain ⟨he,hu⟩ := claim_ends ha hr
  refine ⟨hw.heads.size.trans_lt ha.heads,hw.data.size.trans_lt ha.data,?_,?_⟩
  · simp only [issued,makeLease,Reservation.table,he,hw.heads.size]
    exact hr.1
  · simp only [issued,makeLease,Reservation.table,hu,hw.data.size]
    exact hr.2

/-- The observational contract at a scope boundary. Words in the
free suffix need not be restored. -/
structure Restored (a b : Store n) : Prop where
  top : b.top = a.top
  heads : b.mem.headers.size = a.mem.headers.size
  data : b.mem.images.size = a.mem.images.size
  left : ∀ i, i < a.top.heads.val → b.mem.headers[i]? = a.mem.headers[i]?
  right : ∀ i, i < a.top.data.val → b.mem.images[i]? = a.mem.images[i]?

theorem release_spec (ha : Valid a) (hr : Room a (request N p)) :
    Restored a (release (issued a N p)) := by
  have h := fill_spec ha hr
  exact ⟨rfl,h.heads.size,h.data.size,h.heads.below,h.data.below⟩

end DyadicRank.Sieve.Pinned.Discovery.Pool
