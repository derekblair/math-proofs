import HasseRecordBoundary

/-! Seek into the first width copy after record production. The same
compiled label is live after each of W forks, including at the empty
test. A bounded window may cross that test into the restoration loop. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def forkMemory (I : Input) (i : ℕ) : Packed.Memory Bus :=
  let W := Reader.pairWidth 0 I.n
  (packedRecords I)[lag .pw ↦ Packed.block true (W-i)]
    [lag .t1 ↦ Packed.block true i][lag .qw ↦ Packed.block true i]

private def spread (s : Store Bus) (W i : ℕ) : Store Bus :=
  s[lag .pw ↦ unary (W-i)][lag .t1 ↦ unary i][lag .qw ↦ unary i]

private theorem unpack_fork (I : Input) (i : ℕ) :
    Packed.unpack (forkMemory I i) =
      spread (Packed.unpack (packedRecords I)) (Reader.pairWidth 0 I.n) i := by
  simp only [forkMemory, Packed.unpack_write, Packed.expand_block, spread, unary]

private theorem fork_step (s : Store Bus) (W i : ℕ) (hi : i < W) :
    execute (forkCode (lag .pw) (lag .t1) (lag .qw)) (spread s W i) =
      (some true, spread s W (i+1)) := by
  have left : spread s W i (lag .pw) = true :: unary (W-(i+1)) := by
    change unary (W-i) = _
    rw [show W-i = W-(i+1)+1 by omega, unary_succ]
  have tmp : spread s W i (lag .t1) = unary i := rfl
  have width : spread s W i (lag .qw) = unary i := rfl
  simp only [forkCode, execute, left, List.head?_cons, List.tail_cons,
    Function.update_of_ne (by decide : lag .t1 ≠ lag .pw),
    Function.update_of_ne (by decide : lag .qw ≠ lag .t1),
    Function.update_of_ne (by decide : lag .qw ≠ lag .pw), tmp, width,
    show true :: unary i = unary (i+1) from (unary_succ i).symm]
  congr 1
  unfold spread
  funext x
  chain_at x [lag .qw, lag .t1, lag .pw]

theorem fork_trace (I : Input) (h : (Exec.core I).length = 0)
    (i : ℕ) (hi : i ≤ Reader.pairWidth 0 I.n) :
    Trace pairedCode (some .header) (slots (encodeInput I) List.nil List.nil List.nil)
      (some pairedSite.right.right.beginAt) (Packed.unpack (forkMemory I i))
      (recordBoundary I.n + i) := by
  rw [unpack_fork]
  induction i with
  | zero =>
    have start : spread (Packed.unpack (packedRecords I)) (Reader.pairWidth 0 I.n) 0 =
        Packed.unpack (packedRecords I) := by
      have hp : Packed.unpack (packedRecords I) (lag .pw) = unary (Reader.pairWidth 0 I.n) := by
        show Packed.expand (Packed.block true (Reader.pairWidth 0 I.n)) = _
        exact Packed.expand_block _ _
      have ht : Packed.unpack (packedRecords I) (lag .t1) = [] := rfl
      have hq : Packed.unpack (packedRecords I) (lag .qw) = [] := rfl
      have clear : Function.update (Packed.unpack (packedRecords I)) (lag .t1) (unary 0) =
          Packed.unpack (packedRecords I) := by
        rw [unary_zero, ← ht, Function.update_eq_self]
      rw [spread, Nat.sub_zero, ← hp, Function.update_eq_self, clear, unary_zero,
        ← hq, Function.update_eq_self]
    rw [start, Nat.add_zero]
    exact record_boundary I h
  | succ i ih =>
    let site : Site pairedCode (forkAll (lag .pw) (lag .t1) (lag .qw)) :=
      pairedSite.right.right.left.left.left
    have step := site.repeatStep (fork_step (Packed.unpack (packedRecords I)) _ i hi)
    rw [show recordBoundary I.n + (i+1) = 1 + (recordBoundary I.n + i) by omega]
    exact (ih (by omega)).append step

def recordWindow (I : Input) (i length : ℕ) :=
  Packed.advance pairedCode length (some pairedSite.right.right.beginAt) (forkMemory I i)

/-- For every further live instruction, the two *complete* endpoints
agree with the pair at the absolute header-relative index. -/
theorem window_edge (I : Input) (h : (Exec.core I).length = 0)
    (i : ℕ) (hi : i ≤ Reader.pairWidth 0 I.n) (k : ℕ) (l : Label pairedBody.Lbl)
    (live : (recordWindow I i k).1 = some l) :
    (pairedLog I)[recordBoundary I.n + i + k]? =
      some (Packed.edge pairedCode l (recordWindow I i k).2) := by
  have run := Packed.advance_live pairedCode k (some pairedSite.right.right.beginAt)
    (forkMemory I i) (by
      change (recordWindow I i k).1 ≠ none
      rw [live]
      simp)
  change Trace pairedCode _ _ (recordWindow I i k).1
    (Packed.unpack (recordWindow I i k).2) k at run
  rw [live] at run
  rw [Nat.add_comm _ k]
  exact Packed.log_edge (paired_log I).1 ((fork_trace I h i hi).append run)

end HasseCounting.Stack.SampleSweep.Segment
