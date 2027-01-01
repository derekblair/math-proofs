import HasseWitnessLiteral
import HasseCopyCursor

/-! Exact base-five action words throughout both loops of the first
reconstruction copy, at the original width. The exits are operations
in their own right, even though the empty stack does not change. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Actions
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

section
variable {K L : Type} [DecidableEq K] {P : Program K L} {X Y Z : K}

private theorem fork_stamp (site : Site P (forkAll X Y Z)) (s : Store K) (n : ℕ)
    (src : s X = unary n) :
    stamp (P site.beginAt) s = if n = 0 then 5 else 199 := by
  change stamp (P (site.addr (.inl ()))) s = _
  rw [site.placed (.inl ())]
  simp only [stamp, forkAll, Flow.code, forkCode, Code.mount, actions, src]
  cases n <;> rfl

private theorem move_stamp (site : Site P (moveAll X Y)) (s : Store K) (n : ℕ)
    (src : s X = unary n) :
    stamp (P site.beginAt) s = if n = 0 then 5 else 39 := by
  change stamp (P (site.addr (.inl ()))) s = _
  rw [site.placed (.inl ())]
  simp only [stamp, moveAll, Flow.code, allCode, Code.mount, actions, src]
  cases n <;> rfl

end

/-- Every successful fork reads one mark and pushes two. Each
successful restore reads one and pushes one. At the common last
index of the two loops each reads an empty stack. -/
theorem copy_actions (I : Input) (h : (Exec.core I).length = 0)
    (i : ℕ) (hi : i ≤ Reader.pairWidth 0 I.n) :
    let W := Reader.pairWidth 0 I.n
    let b := recordBoundary I.n
    (allCodes I)[b+i]? = some (if i = W then 5 else 199) ∧
    (allCodes I)[b+(W+1)+i]? = some (if i = W then 5 else 39) := by
  let W := Reader.pairWidth 0 I.n
  have zero : W-i = 0 ↔ i = W := by omega
  constructor
  · rw [allCodes, codes, List.getElem?_map, copy_edge I h i (by omega)]
    dsimp only [copyPoint]
    rw [ite_eq_left hi]
    let site : Site pairedCode (forkAll (lag .pw) (lag .t1) (lag .qw)) :=
      pairedSite.right.right.left.left.left
    change some (stamp (pairedCode site.beginAt) (Packed.unpack (forkMemory I i))) = _
    have src : Packed.unpack (forkMemory I i) (lag .pw) = unary (W-i) :=
      Packed.expand_block true (W-i)
    rw [fork_stamp site _ _ src]
    simp only [zero]
    rfl
  · rw [allCodes, codes, List.getElem?_map, Nat.add_assoc, copy_edge I h (W+1+i) (by omega)]
    dsimp only [copyPoint]
    rw [ite_eq_right (show ¬ W+1+i ≤ W by omega), Nat.add_sub_cancel_left]
    let site : Site pairedCode (moveAll (lag .t1) (lag .pw)) :=
      pairedSite.right.right.left.left.right
    change some (stamp (pairedCode site.beginAt) (Packed.unpack (restoreMemory I i))) = _
    have src : Packed.unpack (restoreMemory I i) (lag .t1) = unary (W-i) :=
      Packed.expand_block true (W-i)
    rw [move_stamp site _ _ src]
    simp only [zero]
    rfl

end HasseCounting.Stack.SampleSweep.Segment.Witness
