import MathProofs.DyadicRank.DestinationStep

/-! The job list is a specification only. The sweep returns the
writer, the three discovery counters and the sizing observations. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Destination
open Route (Input)
open Scratch (padded survey)
open Neighbor (Index vertices)
open Linked (accepted nodeCount)
open Finset
variable {n : ℕ} {S : Type}

theorem loop_spec (port : Port n S) (N : Input n) (p : ℕ) (s : State n S) (xs : List (Fin n))
    (hs : Ready (padded N p) p s) :
    let b := (host (Forward.mirror N) p).1
    let z := xs.foldl (step port (padded N p) p) s
    Ready (padded N p) p z ∧ z.sink.out = (scan b p xs).1.foldl port.emit s.sink.out ∧
      z.visits = s.visits + (xs.map fun x => (events b x).length).sum ∧
      z.pushes = s.pushes + (xs.map fun x => accepted x (events b x)).sum ∧
      z.touches = s.touches + (xs.map fun x => (group x (events b x)).touched.length).sum := by
  induction xs generalizing s with
  | nil => exact ⟨hs,rfl,rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨hb,ho,hv,hm,ht⟩ := step_spec port N p s x hs
    let b := (host (Forward.mirror N) p).1
    have he : (scan b p (x::xs)).1 = Linked.batch b p x ++ (scan b p xs).1 := rfl
    dsimp only [b] at he
    obtain ⟨hr,hw,h₁,h₂,h₃⟩ := ih (step port (padded N p) p s x) hb
    simp only [List.foldl_cons,he,List.foldl_append,List.map_cons,List.sum_cons]
    refine ⟨hr,hw.trans ?_,h₁.trans ?_,h₂.trans ?_,h₃.trans ?_⟩
    · rw [ho]
    · rw [hv,add_assoc]
    · rw [hm,add_assoc]
    · rw [ht,add_assoc]

def initial (a : Index n) (p : ℕ) (w : S) : State n S × ℕ × ℕ :=
  if p = 0 then (⟨⟨#[],#[]⟩,⟨#[],w⟩,0,0,0⟩,0,0) else
    let t := Scratch.counted a
    let h := Array.replicate n (Linked.cell n 0 0)
    (⟨Scratch.reserve n t.1,⟨h,w⟩,0,0,0⟩,t.1.val,t.2)

theorem initial_ready (N : Input n) (p : ℕ) (w : S) :
    Ready (padded N p) p (initial (padded N p) p w).1 := by
  intro hp
  simp only [initial,ite_eq_right hp,Scratch.counted_spec N hp]
  exact ⟨Scratch.reserve_spec N hp,Linked.blank_start n⟩

def dispatch (port : Port n S) (a : Index n) (p : ℕ) (w : S) :=
  let t := initial a p w
  (vertices (step port a p) t.1,t.2)

theorem dispatch_spec (port : Port n S) (N : Input n) (p : ℕ) (w : S) :
    let b := (host (Forward.mirror N) p).1
    let z := dispatch port (padded N p) p w
    Ready (padded N p) p z.1 ∧ z.1.sink.out = (Forward.order N p).foldl port.emit w ∧
      z.1.visits = (∑ x, (events b x).length) ∧ z.1.pushes = nodeCount b ∧
      z.1.touches = touchedCount b ∧ z.2.1 = Scratch.slots N p ∧ z.2.2 = Growth.length N p := by
  let t := initial (padded N p) p w
  have ht : t.1.sink.out = w ∧ t.1.visits = 0 ∧ t.1.pushes = 0 ∧ t.1.touches = 0 ∧
      t.2.1 = Scratch.slots N p ∧ t.2.2 = Growth.length N p := by
    by_cases hp : p = 0
    · simp [t,initial,hp,Scratch.slots,Growth.length]
    · simp [t,initial,hp,Scratch.slots,Growth.length,Scratch.counted_spec N hp]
  obtain ⟨hr,hw,hv,hc,hu⟩ := loop_spec port N p t.1 (List.finRange n) (initial_ready N p w)
  rw [ht.1] at hw
  rw [ht.2.1,zero_add,← List.sum_toFinset _ (List.nodup_finRange n),ids] at hv
  rw [ht.2.2.1,zero_add,← List.sum_toFinset _ (List.nodup_finRange n),ids] at hc
  rw [ht.2.2.2.1,zero_add,← List.sum_toFinset _ (List.nodup_finRange n),ids] at hu
  simp only [dispatch,Neighbor.vertices_spec]
  exact ⟨hr,hw,hv,hc,hu,ht.2.2.2.2⟩

def sweep (a : Index n) (p : ℕ) := dispatch (growing n) a p (start n)

theorem sweep_spec (N : Input n) (p : ℕ) :
    let b := (host (Forward.mirror N) p).1
    let z := sweep (padded N p) p
    Ready (padded N p) p z.1 ∧ Written z.1.sink.out (Forward.order N p) ∧
      z.1.visits = (∑ x, (events b x).length) ∧ z.1.pushes = nodeCount b ∧
      z.1.touches = touchedCount b ∧ z.2.1 = Scratch.slots N p ∧ z.2.2 = Growth.length N p := by
  obtain ⟨hr,hw,ht⟩ := dispatch_spec (growing n) N p (start n)
  refine ⟨hr,?_,ht⟩
  unfold sweep
  rw [hw]
  exact written (Forward.covers N p)

end DyadicRank.Sieve.Pinned.Discovery.Destination
