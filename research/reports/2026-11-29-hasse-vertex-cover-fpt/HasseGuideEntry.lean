import HasseGuideRun
import HasseFrozenReach

/-! At offset zero, route validity gives a zero-step trace.
Use that trace to identify the instruction and the exact entry
heights without reducing the products in the route definition. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

open HasseVertexCoverFPT

private def localSite : Site (asRoutine finishWidth).prog finishWidth where
  addr := Sum.inl
  next := .inr ()
  read := Sum.elim some (fun _ => none)
  read_eq := by intro i x; cases i <;> simp
  placed _ := rfl

private theorem zero_trace {K L : Type} [DecidableEq K] {P : Program K L}
    {l j : L} {s t : Store K} (tr : Trace P (some l) s (some j) t 0) :
    l = j ∧ s = t := by
  cases tr
  exact ⟨rfl,rfl⟩

theorem width_zero (I : Input) :
    (widthPoint I 0).1 = builder.start ∧
      ∀ k, Packed.unpack (widthPoint I 0).2 (wire.map k) =
        Packed.unpack (widthSeed 66283 I.n (widthRest I)) k := by
  let route := widthRoute 66283 I.n (widthRest I)
  have lt : 0 < route.ticks := by
    change 0 < finishCost 66283 I.n
    unfold finishCost
    exact Nat.add_pos_right _ (Nat.zero_lt_succ 66283)
  have tr := (width_route_valid 66283 I.n (widthRest I) localSite).2 0 lt
  obtain ⟨lab,store⟩ := zero_trace tr
  constructor
  · have mapped := congrArg mountPC
      (congrArg (Sum.elim internal (fun _ => builder.next)) lab)
    exact mapped.symm
  · intro k
    unfold widthPoint
    dsimp only
    rw [pack_width,Rename.embed_map,← store]

private theorem current {I : Input} {s : Active} (valid : Aligned I s)
    (time : s.acc.steps = widthBoundary I.n) (h : (Exec.core I).length = 0) :
    s.pc = some builder.start ∧ memory s.stacks 0 = Packed.unpack (widthPoint I 0).2 := by
  have hit := (width_edge I h 0 (by unfold finishCost; exact Nat.add_pos_right _ (Nat.zero_lt_succ 66283))).1
  rw [Nat.add_zero,← time,← List.head?_drop] at hit
  have links := valid.remaining
  cases cut : (pairedLog I).drop s.acc.steps with
  | nil => rw [cut] at hit; contradiction
  | cons x xs =>
    rw [cut,Replay.Linked] at links
    rw [cut,List.head?_cons] at hit
    have src := (congrArg Prod.fst (Option.some.inj hit)).symm.trans links.1
    have label : some (widthPoint I 0).1 = s.pc := congrArg (fun c => c.l) src
    rw [(width_zero I).1] at label
    exact ⟨label.symm,congrArg (fun c => c.stk) src.symm⟩

theorem live_file (I : Input) (h : (Exec.core I).length = 0) (a b : ℕ) :
    let s := (Tandem.reach I a b (widthBoundary I.n)).lead.state
    s.acc.steps = widthBoundary I.n ∧ s.pc = some builder.start ∧ WidthFile 66283 I.n s.stacks := by
  let p := Tandem.reach I a b (widthBoundary I.n)
  have first := Tandem.predict_width I h 0 (by unfold finishCost; exact Nat.add_pos_right _ (Nat.zero_lt_succ 66283))
  have bound := (List.getElem?_eq_some_iff.mp first).1
  rw [(capture_all I).2] at bound
  have time : p.lead.state.acc.steps = widthBoundary I.n :=
    (Tandem.reach_time I a b (widthBoundary I.n)).trans (min_eq_left (by omega))
  obtain ⟨label,store⟩ := current p.lead.valid time h
  obtain ⟨fixed,keys,tapes⟩ := Tandem.reach_frozen I a b (widthBoundary I.n)
  have take (k : Reg) (ne : wire.map k ≠ .source) (n : ℕ)
      (height : Packed.unpack (widthSeed 66283 I.n (widthRest I)) k = unary n) :
      read (wire.map k) p.lead.state.stacks = unitMarks n := by
    exact tapes (wire.map k) ne n (by rw [store,(width_zero I).2,height])
  refine ⟨time,label,⟨fixed,keys⟩,take .size (by decide) I.n (Packed.expand_block true I.n),
    take .base (by decide) 66283 (Packed.expand_block true 66283),take .a (by decide) 0 rfl,
    take .b (by decide) 0 rfl,take .c (by decide) 0 rfl,take .d (by decide) 0 rfl,
    take .pw (by decide) 0 rfl,take .save (by decide) 0 rfl,take .tmp (by decide) 0 rfl,
    take .aux (by decide) 0 rfl⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
