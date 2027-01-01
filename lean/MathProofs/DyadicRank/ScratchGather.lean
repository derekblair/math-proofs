import MathProofs.DyadicRank.ScratchRow

/-! Each suffix of the specification corresponds to one processed
prefix of visits. Bound its two cursor values before writing the
next node and, on a new head, the next endpoint. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Scratch
open Arena (Word)
open Route (Input)
open Neighbor (Index read)
open Linked (Heads Blank)
open Packed (headWidth)
variable {n p : ℕ} {h : Heads n} {s : Store n} {b : Word (headWidth n)}

theorem fold_models (x : Fin n) (ts : List (Key n)) (hd : ts.Nodup)
    (hh : Blank n h) (hs : Sized s b) (hl : ts.length ≤ b.val) :
    Models (ts.foldr (visit x) (beginRow s h)) (ts.foldr (Linked.visit x) (Linked.start n h)) b := by
  induction ts with
  | nil => exact begin_models hs h
  | cons t ts ih =>
    have ht : ts.length ≤ b.val := (Nat.le_succ _).trans hl
    have hm := ih (List.nodup_cons.mp hd).2 ht
    obtain ⟨hr,_,he⟩ := Linked.fold_spec x (t::ts) hd hh
    obtain ⟨hi,hc⟩ := group_indexed x (t::ts)
    have hn := he.trans_le ((Linked.accepted_le x _).trans hl)
    have hu := hr.live_size.trans_le (le_min (Linked.ids_le hi.1) (hc.trans hl))
    rw [← clip_spec n b] at hu
    exact hm.visit x t hn hu

def collect (a : Index n) (x : Fin n) (s : Store n) (h : Heads n) :=
  read a x (fun y r => read a y (fun z => visit x (y,z)) r) (beginRow s h)

theorem collect_spec (N : Input n) (hp : p ≠ 0) (x : Fin n) (hh : Blank n h)
    (hs : Sized s (survey (padded N p))) :
    Models (collect (padded N p) x s h) (Neighbor.collect (padded N p) x h)
      (survey (padded N p)) := by
  have hl := (survey_iff N hp _).mp le_rfl x
  simp only [collect,Neighbor.collect,read_spec N hp]
  rw [Linked.fold_visits (visit x) (neighbors N),Linked.fold_sources x (neighbors N)]
  exact fold_models x _ (events_spec (Forward.mirror N) x).1 hh hs hl

theorem represents (N : Input n) (hp : p ≠ 0) (x : Fin n) (hh : Blank n h) :
    Linked.Represents (Neighbor.collect (padded N p) x h)
      (group x (events (prepare (Forward.mirror N)).1 x)) := by
  rw [padded,Growth.collect_eq N hp,Neighbor.collect_eq (Forward.source_spec N hp).1]
  exact (Linked.gather_spec _ x (events_spec (Forward.mirror N) x).1 hh).1

end DyadicRank.Sieve.Pinned.Discovery.Scratch
