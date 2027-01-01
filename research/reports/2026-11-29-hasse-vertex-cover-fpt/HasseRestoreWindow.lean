import HassePairedCursor

/-! The second loop of the unshortened width copy. Each move restores
one mark to pw. Both empty tests are actual instructions of pairedCode. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def restoreMemory (I : Input) (i : ℕ) : Packed.Memory Bus :=
  let W := Reader.pairWidth 0 I.n
  (packedRecords I)[lag .pw ↦ Packed.block true i]
    [lag .t1 ↦ Packed.block true (W-i)][lag .qw ↦ Packed.block true W]

def restoreLabel := pairedSite.right.right.left.left.right.beginAt

private theorem empty_fork (I : Input) :
    let W := Reader.pairWidth 0 I.n
    Trace pairedCode (some pairedSite.right.right.beginAt) (Packed.unpack (forkMemory I W))
      (some restoreLabel) (Packed.unpack (restoreMemory I 0)) 1 := by
  let W := Reader.pairWidth 0 I.n
  let s := Packed.unpack (forkMemory I W)
  have same : restoreMemory I 0 = forkMemory I W := by
    simp only [restoreMemory, forkMemory, W, Nat.sub_zero, Nat.sub_self]
  have empty : s (lag .pw) = [] := by
    change Packed.expand (Packed.block true (W-W)) = []
    rw [Nat.sub_self]; rfl
  have stop : execute (forkCode (lag .pw) (lag .t1) (lag .qw)) s = (some false,s) := by
    simp only [forkCode, execute, empty, List.head?_nil, List.tail_nil]
    rw [← empty, Function.update_eq_self]
  dsimp only
  rw [same]
  exact (Runs.exit (p := .nop) stop).trace pairedSite.right.right.left.left.left.placed

private def returning (s : Store Bus) (W i : ℕ) : Store Bus :=
  s[lag .pw ↦ unary i][lag .t1 ↦ unary (W-i)][lag .qw ↦ unary W]

private theorem restore_step (s : Store Bus) (W i : ℕ) (hi : i < W) :
    execute (allCode (lag .t1) (lag .pw)) (returning s W i) =
      (some true, returning s W (i+1)) := by
  have tmp : returning s W i (lag .t1) = true :: unary (W-(i+1)) := by
    change unary (W-i) = _
    rw [show W-i = W-(i+1)+1 by omega, unary_succ]
  have src : returning s W i (lag .pw) = unary i := rfl
  simp only [allCode, execute, tmp, List.head?_cons, List.tail_cons,
    Function.update_of_ne (by decide : lag .pw ≠ lag .t1), src,
    show true :: unary i = unary (i+1) from (unary_succ i).symm]
  congr 1
  unfold returning
  funext x
  by_cases hq : x = lag .qw
  · subst x; rfl
  by_cases ht : x = lag .t1
  · subst x; rfl
  by_cases hp : x = lag .pw
  · subst x; rfl
  simp only [Function.update_of_ne hq, Function.update_of_ne ht, Function.update_of_ne hp]

def restoreBoundary (n : ℕ) := recordBoundary n + Reader.pairWidth 0 n + 1

theorem restore_trace (I : Input) (h : (Exec.core I).length = 0)
    (i : ℕ) (hi : i ≤ Reader.pairWidth 0 I.n) :
    Trace pairedCode (some .header) (slots (encodeInput I) List.nil List.nil List.nil)
      (some restoreLabel) (Packed.unpack (restoreMemory I i)) (restoreBoundary I.n + i) := by
  induction i with
  | zero =>
    rw [Nat.add_zero, restoreBoundary, Nat.add_comm _ 1]
    exact (fork_trace I h _ le_rfl).append (empty_fork I)
  | succ i ih =>
    let site : Site pairedCode (moveAll (lag .t1) (lag .pw)) :=
      pairedSite.right.right.left.left.right
    have move := site.repeatStep (restore_step (Packed.unpack (packedRecords I)) _ i hi)
    have unpack (j : ℕ) : Packed.unpack (restoreMemory I j) =
        returning (Packed.unpack (packedRecords I)) (Reader.pairWidth 0 I.n) j := by
      simp only [restoreMemory, Packed.unpack_write, Packed.expand_block, returning, unary]
    rw [← unpack i, ← unpack (i+1)] at move
    rw [show restoreBoundary I.n + (i+1) = 1 + (restoreBoundary I.n+i) by omega]
    exact (ih (by omega)).append move

end HasseCounting.Stack.SampleSweep.Segment
