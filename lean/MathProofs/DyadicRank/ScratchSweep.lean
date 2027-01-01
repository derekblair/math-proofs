import MathProofs.DyadicRank.ScratchDrain

/-! Keep the two arrays across every source boundary. The entire
run, including the packing meter and all three counters, agrees
with the sweep using fresh compact arrays. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Scratch
open Linked (Blank)
open Neighbor (Index Run)
open Route (Input)
variable {n p L : ℕ}

structure State (n L : ℕ) where
  work : Store n
  run : Run n L

def step (a : Index n) (p fixed stride : ℕ) (s : State n L) (x : Fin n) : State n L :=
  let t := s.run
  let r := collect a x s.work t.sink.heads
  let z := release p fixed stride x r t.sink.out
  ⟨retain r,⟨z,t.visits+r.visits,t.pushes+r.nodes.pos.val,t.touches+r.live.pos.val⟩⟩

def Ready (a : Index n) (s : State n L) : Prop :=
  Sized s.work (survey a) ∧ Blank n s.run.sink.heads

theorem step_spec (N : Input n) (hp : p ≠ 0) (fixed stride : ℕ) (s : State n L)
    (x : Fin n) (hs : Ready (padded N p) s) :
    let z := step (padded N p) p fixed stride s x
    Ready (padded N p) z ∧ z.run = Neighbor.step (padded N p) p fixed stride s.run x := by
  have hm := collect_spec N hp x hs.2 hs.1
  have hr := represents N hp x hs.2
  have hi := (group_indexed x (events (prepare (Forward.mirror N)).1 x)).1
  have he := release_eq p fixed stride x s.run.sink.out hm hr hi
  have hb := (Neighbor.release_spec p fixed stride x hr hi s.run.sink.out).1
  refine ⟨⟨hm.sized,?_⟩,?_⟩
  · simp only [step,he]
    exact hb
  · simp only [step,Neighbor.step,ite_eq_right hp,he,hm.visits,hm.nodes.cursor,hm.live.cursor]

theorem loop_spec (N : Input n) (hp : p ≠ 0) (fixed stride : ℕ) (s : State n L)
    (xs : List (Fin n)) (hs : Ready (padded N p) s) :
    let z := xs.foldl (step (padded N p) p fixed stride) s
    Ready (padded N p) z ∧ z.run = xs.foldl (Neighbor.step (padded N p) p fixed stride) s.run := by
  induction xs generalizing s with
  | nil => exact ⟨hs,rfl⟩
  | cons x xs ih =>
    obtain ⟨ht,he⟩ := step_spec N hp fixed stride s x hs
    obtain ⟨hu,hr⟩ := ih _ ht
    rw [List.foldl_cons,List.foldl_cons]
    exact ⟨hu,hr.trans (by rw [he])⟩

end DyadicRank.Sieve.Pinned.Discovery.Scratch
