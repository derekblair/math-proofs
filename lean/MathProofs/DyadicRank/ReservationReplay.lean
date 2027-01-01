import MathProofs.DyadicRank.ReservationWriter

/-! Reuse the measured scratch state, including the cleared heads.
If the measured directory is empty, no replay is needed. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Reservation
open Route (Input)
open Arena (narrow narrow_ok)
open Cache.Slots.Deferred (before before_spec)
open Packed (directory contents high imageCount directory_length contents_eq)
open Scratch (padded)
variable {n p : ℕ} {N : Input n} {a : Banks n}

structure Written (a : Banks n) (w : Writer n) (js : List (Job n)) : Prop where
  heads : Prefix a.table.headers w.heads (directory 0 js)
  data : Prefix a.table.images w.data (contents js)
  peak : w.peak.val = high 0 1 js

theorem written (ha : Enough a N p) :
    Written a ((Forward.order N p).foldl emit (start a)) (Forward.order N p) := by
  have h := Forward.covers N p
  obtain ⟨hh,hx,hv⟩ := write_spec (a := a) (hs := []) (xs := [])
    (Forward.order N p) (start a) (reset_prefix a.heads) (reset_prefix a.data)
    (by rw [List.length_nil,zero_add,h.count]; exact ha.1)
    (by rw [List.length_nil,zero_add,contents_eq h]; exact ha.2) (Forward.high_fit h)
  have hz : (start a).peak.val = 0 := narrow_ok _ _ (by positivity)
  exact ⟨hh,hx,hv.trans (by rw [hz,max_eq_right (Nat.zero_le _)])⟩

def nonempty (s : Lengths n) := (before (narrow _ 0) s.heads).1

theorem nonempty_iff (N : Input n) (p : ℕ) :
    nonempty (measure (padded N p) p).1.sink.out = true ↔ 0 < (eligible N p).card := by
  have he := (measure_spec N p).2.1
  simp only [nonempty,before_spec,narrow_ok (Packed.headWidth n) 0 (by positivity),
    he,decide_eq_true_eq]

def restart (s : Destination.State n (Lengths n)) (w : Writer n) :
    Destination.State n (Writer n) :=
  ⟨s.work,⟨s.sink.heads,w⟩,0,0,0⟩

def replayFrom (b : Neighbor.Index n) (p : ℕ) (s : Destination.State n (Lengths n)) (w : Writer n) :=
  if nonempty s.sink.out then
    (Neighbor.vertices (Destination.step (writer n) b p) (restart s w)).sink.out
  else w

theorem replayFrom_eq (N : Input n) (p : ℕ) (w : Writer n) :
    replayFrom (padded N p) p (measure (padded N p) p).1 w =
      (Forward.order N p).foldl emit w := by
  let s := (measure (padded N p) p).1
  have hr : Destination.Ready (padded N p) p (restart s w) := (measure_spec N p).1
  have hw := (Destination.loop_spec (writer n) N p (restart s w) (List.finRange n) hr).2.1
  simp only [replayFrom,nonempty_iff]
  split
  · rw [Neighbor.vertices_spec]
    exact hw
  · rename_i h
    have hz : Forward.order N p = [] := List.length_eq_zero_iff.mp
      ((Forward.covers N p).count.trans (Nat.eq_zero_of_le_zero (le_of_not_gt h)))
    rw [hz,List.foldl_nil]

def replay (b : Neighbor.Index n) (p : ℕ) (s : Destination.State n (Lengths n)) (a : Banks n) :=
  replayFrom b p s (start a)

def output (a : Banks n) (N : Input n) (p : ℕ) :=
  replay (padded N p) p (measure (padded N p) p).1 a

theorem output_eq (a : Banks n) (N : Input n) (p : ℕ) :
    output a N p = (Forward.order N p).foldl emit (start a) :=
  replayFrom_eq N p (start a)

theorem output_spec (ha : Enough a N p) :
    Written a (output a N p) (Forward.order N p) := by
  rw [output_eq]
  exact written ha

theorem Written.lengths {w : Writer n} (h : Written a w (Forward.order N p)) :
    w.heads.pos.val = (eligible N p).card ∧ w.data.pos.val = imageCount N p := by
  have hc := Forward.covers N p
  exact ⟨h.heads.cursor.trans ((directory_length 0 _).trans hc.count),
    h.data.cursor.trans (contents_eq hc)⟩

end DyadicRank.Sieve.Pinned.Discovery.Reservation
