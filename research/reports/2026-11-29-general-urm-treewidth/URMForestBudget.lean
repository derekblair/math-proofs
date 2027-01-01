import URMForestRipple

/-!
Price the replacement of the two arithmetic calls over the entire
padded schedule in terms of the graph parameters. The original
controller bound still includes unit-price calls for proposals.
-/
set_option autoImplicit false
namespace URMForestLift.Reduction.Summary.Bits.Program.Ordered.Ripple
open URMBitRun.Graph URMSeparator URMBitRun.Trial
variable {p w : ℕ} (es : List (URMBitRun.Graph.Row p w))

def arithmetic (b D R : ℕ) := D * 2^Width.total b * (10*R+11)

theorem time (tail : Word) :
    RipplePacket.time es tail = SignedPacket.time es tail +
      arithmetic (width es+1) (tree es).nodes (PacketReply.field es) := by
  have delay (b j R C : ℕ) :
      Dispatch.delay j R C (RippleWorker.time b R C) =
      Dispatch.delay j R C (Uniform.time b R C) + (10*R+11) := by
    unfold Dispatch.delay RippleWorker.time Measure.time HalfSum.time
    omega
  simp only [RipplePacket.time,SignedPacket.time,delay,Session.time,arithmetic,Nat.mul_add]
  omega

theorem peak (tail : Word) :
    RipplePacket.peak es tail ≤ SignedPacket.peak es tail + (6*PacketReply.field es+11) := by
  simp only [RipplePacket.peak,SignedPacket.peak,ZeroProbe.peak,Session.peak,
    Handoff.allowance,Dispatch.charge,RippleWorker.space,Measure.space,HalfSum.space]
  omega

def cap (m t w : ℕ) :=
  let b := 4*(t+1)+1
  let D := Slots.budget m (4*(t+1))
  arithmetic b D (Ruler.width b D w)

theorem controls {i j d e : ℕ} (slots : i ≤ j) (nodes : d ≤ e) :
    arithmetic i d (Ruler.width i d w) ≤ arithmetic j e (Ruler.width j e w) := by
  have lg : (i+1).log2 ≤ (j+1).log2 :=
    (Nat.le_log2 (Nat.succ_ne_zero _)).mpr
      ((Nat.log2_self_le (Nat.succ_ne_zero _)).trans (Nat.succ_le_succ slots))
  have k : Width.key i ≤ Width.key j := Nat.mul_le_mul (by omega) (by omega)
  have h : Width.proposal i ≤ Width.proposal j :=
    Nat.succ_le_succ (Nat.mul_le_mul (by omega) (by omega))
  have a : Width.total i ≤ Width.total j := by unfold Width.total; omega
  have c : Ruler.coeff i d ≤ Ruler.coeff j e :=
    Nat.add_le_add (Nat.add_le_add_right a _) (Nat.mul_le_mul nodes h)
  have r : Ruler.width i d w ≤ Ruler.width j e w :=
    Nat.add_le_add_left (Nat.mul_le_mul (Nat.succ_le_succ nodes) c) _
  exact Nat.mul_le_mul (Nat.mul_le_mul nodes (Nat.pow_le_pow_right (by decide) a)) (by omega)

theorem allowance (tail : Word) :
    RipplePacket.time es tail ≤ SignedPacket.time es tail +
      cap es.length (Build.treewidth URMBitRun.Graph.names es) w := by
  rw [time]
  apply Nat.add_le_add_left
  obtain ⟨slots,nodes⟩ := resources es
  rw [Script.length_emit,List.length_nil,Nat.add_zero] at nodes
  apply controls (Nat.succ_le_succ slots)
  exact nodes.trans (Nat.mul_le_mul_left _ (by omega))

end URMForestLift.Reduction.Summary.Bits.Program.Ordered.Ripple
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.Ripple.time
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.Ripple.peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.Ripple.controls
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.Ripple.allowance
