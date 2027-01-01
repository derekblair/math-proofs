import HasseGuideSites

/-! Compose the original twelve submissions on the paired program.
Each step hands the next one the file returned by the strict reader.
No test here calls the retrying reader or the packet producer. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
open Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000



structure WidthFile (m n : ℕ) (v : File Bus) : Prop where
  fixed : Stable v
  size : read (wire.map .size) v = unitMarks n
  base : read (wire.map .base) v = unitMarks m
  a : read (wire.map .a) v = []
  b : read (wire.map .b) v = []
  c : read (wire.map .c) v = []
  d : read (wire.map .d) v = []
  pw : read (wire.map .pw) v = []
  save : read (wire.map .save) v = []
  tmp : read (wire.map .tmp) v = []
  aux : read (wire.map .aux) v = []

theorem builder_pass {m n : ℕ} {v : File Bus} (hm : 3 ≤ m) (h : WidthFile m n v) :
    ∃ w, Accepts pairedCode pairedMatch builder.start builder.stop v w (submission m n) := by
  let x := m*(n+1)
  have mx : 3 ≤ x := hm.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have px : 0 < x := by omega
  have xx : 3 ≤ x*x := mx.trans (Nat.le_mul_of_pos_right _ px)
  let cube := builder.left.left.left.left.left.left.left.left
  let square := cube.left
  let dup := square.left
  let scale := dup.left
  let start := scale.left
  obtain ⟨v1,p1,s1,r1⟩ := setup_pass start.left.copy_site (by decide)
    start.right.push_site h.size h.a h.tmp h.fixed
  obtain ⟨v2,p2,s2,r2⟩ := scale.right.product_site.product_pass (by decide) hm (Nat.succ_pos n)
    (by simp [r1,wire,slot]; exact h.base)
    (by simp [r1,wire,slot]; exact h.save)
    (by rw [r1,ite_eq_left rfl])
    (by simp [r1,wire,slot]; exact h.b)
    (by simp [r1,wire,slot]; exact h.tmp) s1
  obtain ⟨v3,p3,s3,r3⟩ := dup.right.copy_site.flat (y := 0) (by decide) px
    (by rw [r2,ite_eq_left rfl])
    (by simp [r2,r1,wire,slot]; exact h.c)
    (by simp [r2,r1,wire,slot]; exact h.tmp) s2
  obtain ⟨v4,p4,s4,r4⟩ := square.right.product_site.product_pass (by decide) mx px
    (by simp [r3,r2,wire,slot,x])
    (by simp [r3,r2,r1,wire,slot]; exact h.save)
    (by rw [r3,ite_eq_left rfl,Nat.add_zero])
    (by simp [r3,r2,r1,wire,slot]; exact h.d)
    (by simp [r3,r2,r1,wire,slot]; exact h.tmp) s3
  obtain ⟨v5,p5,s5,r5⟩ := cube.right.product_site.product_pass (by decide) xx px
    (by rw [r4,ite_eq_left rfl])
    (by simp [r4,r3,r2,r1,wire,slot]; exact h.save)
    (by simp [r4,r3,r2,wire,slot,x])
    (by simp [r4,r3,r2,r1,wire,slot]; exact h.pw)
    (by simp [r4,r3,r2,r1,wire,slot]; exact h.tmp) s4
  let twice := builder.left.left.left.left.left
  obtain ⟨w,p6⟩ := tail_pass (n := n) twice.left.left.right.double_site twice.left.right.double_site
    twice.right.double_site builder.left.left.left.left.right.drain_site
    builder.left.left.left.right.drain_site builder.left.left.right.drain_site
    builder.left.right.drain_site builder.right.drain_site (by decide) px
    (by omega : 0 < m)
    (by rw [r5,ite_eq_left rfl])
    (by simp [r5,r4,r3,r2,r1,wire,slot]; exact h.aux)
    (by simp [r5,r4,r3,r2,r1,wire,slot]; exact h.tmp)
    (by simp [r5,r4,wire,slot])
    (by simp [r5,r4,r3,wire,slot])
    (by simp [r5,r4,r3,r2,wire,slot,x])
    (by simp [r5,r4,r3,r2,r1,wire,slot])
    (by simp [r5,r4,r3,r2,r1,wire,slot]; exact h.base) s5
  exact ⟨w,((((p1.append p2).append p3.packet).append p4).append p5).append p6.packet⟩

end HasseCounting.Stack.SampleSweep.Segment.Witness.WidthPackets
