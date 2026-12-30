import MathProofs.DyadicRank.NeighborRead
import MathProofs.DyadicRank.LinkedStream

/-! Execute the full source loop. The counters are for accounting.
The zero-arity branch enumerates vertices with the same word loop. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Neighbor
open Linked
open Route (Input)
open Packed (Builder appendJob)
open Finset
variable {n p L : ℕ} {N : Input n} {a : Index n}

structure Run (n L : ℕ) where
  sink : Sink n L
  visits : ℕ
  pushes : ℕ
  touches : ℕ

def step (a : Index n) (p fixed stride : ℕ) (s : Run n L) (x : Fin n) : Run n L :=
  if p = 0 then
    let w := vertices (emptyPair fixed stride x) s.sink.out
    {s with sink := ⟨s.sink.heads,w⟩}
  else
    let b := collect a x s.sink.heads
    ⟨release p fixed stride x b s.sink.out,
      s.visits+b.visits,s.pushes+b.nodes.size,s.touches+b.live.size⟩

/-- The lists on the right are specifications of the three increments. -/
theorem step_spec (fixed stride : ℕ) (s : Run n L) (x : Fin n)
    (ha : p ≠ 0 → Installed N a) (hs : p ≠ 0 → Blank n s.sink.heads) :
    let b := (host N p).1
    let es := events b x
    let z := step a p fixed stride s x
    (p ≠ 0 → Blank n z.sink.heads) ∧
      z.sink.out = (batch b p x).foldl (appendJob fixed stride) s.sink.out ∧
      z.visits = s.visits + es.length ∧ z.pushes = s.pushes + accepted x es ∧
      z.touches = s.touches + (group x es).touched.length := by
  by_cases hp : p = 0
  · subst p
    have he : events (host N 0).1 x = [] := by
      simp [events,expand,keys,host,Route.row,Route.empty]
    simp only [step,ite_true,vertices_spec,he]
    exact ⟨hs,empty_fold fixed stride x (List.finRange n) s.sink.out,rfl,rfl,rfl⟩
  obtain ⟨hr,hv,hm⟩ := gather_spec (prepare N).1 x (events_spec N x).1 (hs hp)
  obtain ⟨hb,ho⟩ := release_spec p fixed stride x hr (group_indexed x _).1 s.sink.out
  simp only [step,host,batch,stage_eq,candidates,ite_eq_right hp,collect_eq (ha hp)]
  have he : payload p (group x (events (prepare N).1 x)) = images (group x (events (prepare N).1 x)) := by
    funext y; simp [payload,hp]
  rw [he]
  exact ⟨fun _ => hb,ho,congrArg (s.visits + ·) hv,congrArg (s.pushes + ·) hm,
    congrArg (s.touches + ·) hr.live_size⟩

def close (s : Run n L) : Builder n L :=
  {s.sink.out with fee := s.sink.out.fee+1}

theorem loop_spec (fixed stride : ℕ) (s : Run n L) (xs : List (Fin n))
    (ha : p ≠ 0 → Installed N a) (hs : p ≠ 0 → Blank n s.sink.heads) :
    let b := (host N p).1
    let z := xs.foldl (step a p fixed stride) s
    close z = Packed.write fixed stride (scan b p xs).1 s.sink.out ∧
      z.visits = s.visits + (xs.map fun x => (events b x).length).sum ∧
      z.pushes = s.pushes + (xs.map fun x => accepted x (events b x)).sum ∧
      z.touches = s.touches + (xs.map fun x => (group x (events b x)).touched.length).sum := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨hb,ho,hv,hm,ht⟩ := step_spec fixed stride s x ha hs
    have he : (scan (host N p).1 p (x::xs)).1 =
        batch (host N p).1 p x ++ (scan (host N p).1 p xs).1 := rfl
    obtain ⟨hw,h₁,h₂,h₃⟩ := ih (step a p fixed stride s x) hb
    simp only [List.foldl_cons,he,write_append,List.map_cons,List.sum_cons]
    refine ⟨hw.trans ?_,h₁.trans ?_,h₂.trans ?_,h₃.trans ?_⟩
    · rw [ho]
    · rw [hv,add_assoc]
    · rw [hm,add_assoc]
    · rw [ht,add_assoc]

def beginRun (p : ℕ) (w : Builder n L) : Run n L :=
  let heads : Heads n := if p = 0 then #[] else Array.replicate n (cell n 0 0)
  ⟨⟨heads,w⟩,0,0,0⟩

def sweep (a : Index n) (p fixed stride : ℕ) (w : Builder n L) :=
  vertices (step a p fixed stride) (beginRun p w)

theorem sweep_spec (fixed stride : ℕ) (w : Builder n L) (ha : p ≠ 0 → Installed N a) :
    let b := (host N p).1
    let z := sweep a p fixed stride w
    close z = Packed.write fixed stride (discover N p).1 w ∧
      z.visits = (∑ x, (events b x).length) ∧ z.pushes = nodeCount b ∧
      z.touches = touchedCount b := by
  have hh : p ≠ 0 → Blank n (beginRun p w).sink.heads := by
    intro hp
    simp only [beginRun,ite_eq_right hp]
    exact blank_start n
  have h := loop_spec fixed stride (beginRun p w) (List.finRange n) ha hh
  simp only [sweep,vertices_spec]
  simpa only [beginRun,zero_add,← List.sum_toFinset _ (List.nodup_finRange n),
    ids,discover,nodeCount,touchedCount] using h

end DyadicRank.Sieve.Pinned.Discovery.Neighbor
