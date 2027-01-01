import HasseViewTags
import HassePairedViews

/-! Classify every compiled instruction by its label and addressed
path. No table of all labels and no equality test on labels is needed.
The observer can discard a tile as soon as it has counted it. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

abbrev PairedTag := PathTag Bus (Label pairedBody.Lbl)

def tagTiles (I : Input) (depth : ℕ) (f : PairedTag) :=
  (pairedViews I depth).map fun x => x.recode pairedCode f

def tagLog (I : Input) (f : PairedTag) := (pairedLog I).map (edgeTag pairedCode f)

theorem tag_tiles (I : Input) (depth : ℕ) (f : PairedTag) :
    (∀ t ∈ tagTiles I depth f, t.Solid) ∧
      (tagTiles I depth f).flatMap Tile.expand = tagLog I f := by
  obtain ⟨solid,plain,edges,_⟩ := paired_views I depth
  constructor
  · intro t mem
    unfold tagTiles at mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact x.solid_recode pairedCode f (solid x hx)
  · refine recode_exact pairedCode _ _ edges ?_ f
    rewrite [plain,(run_actions I depth).2,(capture_all I).1]; rfl

def observeTags {A : Type} (I : Input) (depth : ℕ) (f : PairedTag)
    (see : A → Tile → A) (a : A) :=
  observeViews I depth (fun b x => see b (x.recode pairedCode f)) a

theorem observe_tags {A : Type} (I : Input) (depth : ℕ) (f : PairedTag)
    (see : A → Tile → A) (a : A) :
    let r := observeTags I depth f see a
    r.pc = none ∧ memory r.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
      r.acc = (tagTiles I depth f).foldl see a := by
  rw [tagTiles,List.foldl_map]
  exact (paired_views I depth).2.2.2 A (fun b x => see b (x.recode pairedCode f)) a

def tagCount (I : Input) (depth : ℕ) (f : PairedTag) :=
  observeTags I depth f Tally.visit Tally.start

theorem tag_count (I : Input) (depth : ℕ) (f : PairedTag) :
    let r := tagCount I depth f
    r.pc = none ∧ memory r.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
      r.acc.steps = pairedTicks I ∧
      r.acc.runs = (tagLog I f).foldl WordRuns.one WordRuns.start ∧
      ∀ z, r.acc.hits z = ((tagLog I f).filter (· == z)).length := by
  obtain ⟨halt,out,acc⟩ := observe_tags I depth f Tally.visit Tally.start
  have tags := (tag_tiles I depth f).2
  refine ⟨halt,out,?_,?_,?_⟩
  · rw [tagCount,acc,(Tally.fold_spec _ _ 0).1,tags,tagLog,List.length_map,(paired_log I).2]
    exact Nat.zero_add _
  · rewrite [tagCount,acc,Tally.runs_fold,tags]; rfl
  · intro z
    rw [tagCount,acc,(Tally.fold_spec _ _ z).2,tags]
    simp [Tally.start,Tally.hits]

theorem tag_queries (I : Input) (depth : ℕ) (f : PairedTag) (q : Queries) :
    (observeTags I depth f Queries.visit q).acc =
      (walkPaired I (fun a c d => Queries.one a (edgeTag pairedCode f (c,d))) q).1.2 := by
  rw [(observe_tags I depth f Queries.visit q).2.2,Queries.fold_eq,(tag_tiles I depth f).2,
    tagLog,List.foldl_map]
  exact paired_log_fold I (fun a c d => Queries.one a (edgeTag pairedCode f (c,d))) q

end HasseCounting.Stack.SampleSweep.Segment.Witness
