import HasseViewDrive
import HassePairedFront

/-! A reusable index of the original paired run. The theorem gives all
the edges at once. It does not require a list of positions in advance. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

abbrev PairedView := TileView Bus (Label pairedBody.Lbl)

def observeViews {A : Type} (I : Input) (depth : ℕ) (see : A → PairedView → A) (a : A) :=
  driveViews pairedCode pairedMatch depth see a (some .header) (boot I) (boot_finishes I)

def pairedViews (I : Input) (depth : ℕ) : List PairedView :=
  (observeViews I depth (fun xs x => x :: xs) []).acc.reverse

private theorem rev_fold {A : Type} (xs ys : List A) :
    (xs.foldl (fun acc x => x :: acc) ys).reverse = ys.reverse ++ xs := by
  induction xs generalizing ys with
  | nil => exact (List.append_nil _).symm
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem paired_views (I : Input) (depth : ℕ) :
    let xs := pairedViews I depth
    (∀ x ∈ xs, x.tile.Solid) ∧ xs.map TileView.tile = (recordAll I depth).acc.reverse ∧
      xs.flatMap (fun x => x.edges pairedCode) = pairedLog I ∧
      ∀ (A : Type) (see : A → PairedView → A) (a : A),
        let r := observeViews I depth see a
        r.pc = none ∧ memory r.stacks 0 = slots [] [] [] (encodeCount (count I)) ∧
        r.acc = xs.foldl see a := by
  obtain ⟨xs,w,solid,path,views,plain⟩ :=
    driveViews_spec pairedMatch depth _ _ (boot_finishes I)
  rw [boot_eq] at path
  obtain ⟨edges,output⟩ := (paired_log_iff I _ _).mp path
  have saved : pairedViews I depth = xs := by
    unfold pairedViews observeViews
    rw [views]
    exact rev_fold xs []
  have tiles : (recordAll I depth).acc.reverse = xs.map TileView.tile := by
    unfold recordAll runToHalt
    rw [plain]
    exact rev_fold _ []
  rw [saved]
  refine ⟨solid,tiles.symm,edges,?_⟩
  intro A see a
  unfold observeViews
  rw [views]
  exact ⟨rfl,output,rfl⟩

theorem view_at (I : Input) (depth j : ℕ) :
    (findShot pairedCode (pairedViews I depth) j).map Shot.edge = (pairedLog I)[j]? := by
  rw [findShot_eq,(paired_views I depth).2.2.1]

theorem view_miss (I : Input) (depth j : ℕ) :
    findShot pairedCode (pairedViews I depth) j = none ↔ pairedTicks I ≤ j := by
  have same := view_at I depth j
  rw [← (paired_log I).2,← List.getElem?_eq_none_iff,← same]
  cases findShot pairedCode (pairedViews I depth) j <;> simp

theorem view_agrees (I : Input) (depth other j : ℕ) :
    (findShot pairedCode (pairedViews I depth) j).map Shot.edge =
      (inspectAt I other j).map Shot.edge := by
  rw [view_at,inspect_at,(watch_one I j).2.1]

theorem view_fold (I : Input) (depth : ℕ) {A : Type} (f : PairedWatch A) (a : A) :
    ((pairedViews I depth).flatMap (fun x => x.edges pairedCode)).foldl
      (fun b e => f b e.1 e.2) a = (walkPaired I f a).1.2 := by
  rw [(paired_views I depth).2.2.1,paired_log_fold]

theorem empty_views (depth : ℕ) :
    let I := Points.antichain 0
    let xs := pairedViews I depth
    (xs.map TileView.tile).foldl charge 0 = 54806021878359603266699481585837885 ∧
      ∀ j, (findShot pairedCode xs j).map Shot.edge = (pairedLog I)[j]? ∧
        (findShot pairedCode xs j = none ↔ 54806021878359603266699481585837885 ≤ j) := by
  let I := Points.antichain 0
  have time : pairedTicks I = pairedMinimum := (paired_minimum I).2.mpr rfl
  constructor
  · rw [(paired_views I depth).2.1,charge_eq,(run_actions I depth).2,
      (capture_all I).1,(capture_all I).2,Nat.zero_add,time] <;> rfl
  · intro j
    exact ⟨view_at I depth j,by rw [view_miss,time] <;> rfl⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness
