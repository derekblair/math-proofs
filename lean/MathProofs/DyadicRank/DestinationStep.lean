import MathProofs.DyadicRank.DestinationDrain
import MathProofs.DyadicRank.ScratchReserve
import MathProofs.DyadicRank.ForwardLoad

/-! Both arity branches share one consumer. With no middle
roles the two vertex counters alone enumerate all the jobs. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Destination
open Route (Input)
open Neighbor (vertices Index)
open Scratch (padded survey Sized)
open Linked (Blank batch accepted)
variable {n : ℕ} {S : Type} (port : Port n S)

def pair (x : Fin n) (w : S) (y : Fin n) :=
  if x ≠ y then port.emit w ((x,y),[]) else w

theorem pair_fold (x : Fin n) (ys : List (Fin n)) (w : S) :
    ys.foldl (pair port x) w = (offer 0 x (fun _ => []) ys).foldl port.emit w := by
  induction ys generalizing w with
  | nil => rfl
  | cons y ys ih =>
    rw [List.foldl_cons,ih,offer]
    by_cases h : x ≠ y
    · simp [pair,h,enough]
    · simp [pair,h]

structure State (n : ℕ) (S : Type) where
  work : Scratch.Store n
  sink : Sink n S
  visits : ℕ
  pushes : ℕ
  touches : ℕ

def step (a : Index n) (p : ℕ) (s : State n S) (x : Fin n) : State n S :=
  if p = 0 then
    {s with sink := ⟨s.sink.heads,vertices (pair port x) s.sink.out⟩}
  else
    let r := Scratch.collect a x s.work s.sink.heads
    ⟨Scratch.retain r,release port p x r s.sink.out,s.visits+r.visits,
      s.pushes+r.nodes.pos.val,s.touches+r.live.pos.val⟩

def Ready (a : Index n) (p : ℕ) (s : State n S) : Prop :=
  p ≠ 0 → Sized s.work (survey a) ∧ Blank n s.sink.heads

theorem step_spec (N : Input n) (p : ℕ) (s : State n S) (x : Fin n)
    (hs : Ready (padded N p) p s) :
    let b := (host (Forward.mirror N) p).1
    let es := events b x
    let z := step port (padded N p) p s x
    Ready (padded N p) p z ∧ z.sink.out = (batch b p x).foldl port.emit s.sink.out ∧
      z.visits = s.visits + es.length ∧ z.pushes = s.pushes + accepted x es ∧
      z.touches = s.touches + (group x es).touched.length := by
  by_cases hp : p = 0
  · subst p
    have he : events (host (Forward.mirror N) 0).1 x = [] := by
      simp [events,expand,keys,host,Route.row,Route.empty]
    simp only [step,ite_true,Neighbor.vertices_spec,he]
    exact ⟨fun h => (h rfl).elim,pair_fold port x (List.finRange n) s.sink.out,rfl,rfl,rfl⟩
  obtain ⟨hw,hh⟩ := hs hp
  have hm := Scratch.collect_spec N hp x hh hw
  have hr := Scratch.represents N hp x hh
  have hi := (group_indexed x (events (prepare (Forward.mirror N)).1 x)).1
  obtain ⟨hb,ho⟩ := release_spec port p x s.sink.out hm hr hi
  have hv := hm.visits
  have hc := hm.nodes.cursor
  rw [padded,Growth.collect_eq N hp,Neighbor.collect_eq (Forward.source_spec N hp).1] at hv hc
  obtain ⟨_,hv',hc'⟩ := Linked.gather_spec _ x (events_spec (Forward.mirror N) x).1 hh
  simp only [step,host,batch,stage_eq,candidates,ite_eq_right hp]
  have he : payload p (group x (events (prepare (Forward.mirror N)).1 x)) =
      images (group x (events (prepare (Forward.mirror N)).1 x)) := by
    funext y; simp [payload,hp]
  rw [he]
  exact ⟨fun _ => ⟨hm.sized,hb⟩,ho,congrArg (s.visits + ·) (hv.trans hv'),
    congrArg (s.pushes + ·) (hc.trans hc'),congrArg (s.touches + ·) (hm.live.cursor.trans hr.live_size)⟩

end DyadicRank.Sieve.Pinned.Discovery.Destination
