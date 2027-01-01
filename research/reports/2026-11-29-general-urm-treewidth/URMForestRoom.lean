import URMForestSchedule
import URMPostorderGraphFullScore

/-!
The number of records is the number of distinct introduced edges.
A signed score and the entire radix residue fit inside the existing
packet reply clock, including when the input is empty.
-/
set_option autoImplicit false
namespace URMForestLift.Reduction.Summary.Bits.Program.PacketGraph
open URMBitRun.Graph URMSeparator URMTreewidth Finset
variable {p w t : ℕ} {es : List (URMBitRun.Graph.Row p w)} {d : Script.Code p w t}

theorem counted (h : (td d).SubtreeValid (graph es) t) :
    (td d).introEdges.card = (Simple.records d).length := by
  induction d with
  | leaf => rfl
  | add x i u ih => exact ih h.2.2
  | drop x i u ih => exact ih h.2
  | edge e i j u ih =>
    rw [td,NiceTD.introEdges,card_insert_of_notMem h.2.2.2.1,ih h.2.2.2.2,
      Simple.records,List.length_append,List.length_singleton]
  | join l r il ir =>
    rw [td,NiceTD.introEdges,card_union_of_disjoint h.2.2.1,il h.2.2.2.1,ir h.2.2.2.2,
      Simple.records,List.length_append]

theorem edges (h : Simple.Promise es) :
    (td (tree es)).introEdges.card = es.length :=
  (counted (root h).1).trans (Bitmap.length h)

theorem capacity (h : Simple.Promise es) :
    Bitmap.width es.length w + (es.length+1)*(es.length+1) ≤ PacketReply.field es := by
  let b := width es+1
  let D := (tree es).nodes
  have cnt {t : ℕ} (u : Script.Code p w t) : (Simple.records u).length ≤ u.nodes := by
    induction u <;> simp only [Simple.records,Slots.Tree.nodes,List.length_append,
      List.length_singleton,List.length_nil] <;> omega
  have le : es.length ≤ D := (Bitmap.length h) ▸ cnt (tree es)
  have prop : 1 ≤ Width.proposal b := Nat.succ_pos _
  have total : 1 ≤ Width.total b := by unfold Width.total; omega
  have growth := Nat.mul_le_mul_left D prop
  rw [Nat.mul_one] at growth
  have room : es.length+2 ≤ Ruler.coeff b D := by unfold Ruler.coeff; omega
  have cap : (es.length+1)*(es.length+2) ≤ (D+1)*Ruler.coeff b D := Nat.mul_le_mul (Nat.succ_le_succ le) room
  rw [show es.length+2 = es.length+1+1 by rfl,Nat.mul_succ] at cap
  have log := Nat.log2_le_self es.length
  change Bitmap.width es.length w + _ ≤ w+1+(D+1)*Ruler.coeff b D
  unfold Bitmap.width
  omega

end URMForestLift.Reduction.Summary.Bits.Program.PacketGraph

#print axioms URMForestLift.Reduction.Summary.Bits.Program.PacketGraph.counted
#print axioms URMForestLift.Reduction.Summary.Bits.Program.PacketGraph.edges
#print axioms URMForestLift.Reduction.Summary.Bits.Program.PacketGraph.capacity
