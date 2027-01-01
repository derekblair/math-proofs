import URMPostorderGraphNumber
import URMPostorderGraphInput

/-!
A direct plan from packet bits. One junction uses at most three slot
sweeps. No optimal-width shape enumeration or supplied decomposition.
-/
namespace URMSeparator.Slots
open Shape

variable {E : Type} {t : Nat} (f : E → Nat × Nat)

def pieces : Shape E → Nat
  | .nil | .edge _ => 1
  | .fork a b => pieces a + pieces b + 1

theorem pieces_count {q : Shape E} (h : q.Trim) :
    pieces q ≤ 2*q.rows.length + 1 ∧ (q ≠ .nil → pieces q + 1 = 2*q.rows.length) := by
  induction q with
  | nil => simp [pieces,rows]
  | edge => simp [pieces,rows]
  | fork a b l r =>
    have x := (l h.2.2.1).2 h.1
    have y := (r h.2.2.2).2 h.2.1
    rw [pieces,rows,List.length_append]
    omega

theorem build_nodes (q : Shape E) (out : List Nat) (r : Map t)
    (room : capacity f out q ≤ t+1) :
    (build f out r q).nodes ≤ pieces q * (3*(t+1)+2) := by
  induction q generalizing out r with
  | nil => simp [build,Tree.nodes,pieces]
  | edge e =>
    let j := distinct [(f e).1,(f e).2]
    have le : j.length ≤ t+1 := room
    have small := List.length_filter_le (fun x => decide (x ∉ out)) j
    rw [build,lower,drops_nodes,Tree.nodes,adds_nodes,Tree.nodes,pieces,Nat.one_mul]
    unfold j at *
    omega
  | fork a b l u =>
    rw [capacity] at room
    obtain ⟨size,sub⟩ := Nat.max_le.mp room
    obtain ⟨left,right⟩ := Nat.max_le.mp sub
    let j := junction out (a.verts f) (b.verts f)
    have hl := l _ (assign j out r) left
    have hr := u _ (assign j out r) right
    have filter (xs : List Nat) : (j.filter fun x => decide (x ∉ xs)).length ≤ t+1 :=
      Nat.le_trans (List.length_filter_le _ _) size
    have a' := filter (a.verts f)
    have b' := filter (b.verts f)
    have c' := filter out
    rw [build,lower,drops_nodes,Tree.nodes,raise,raise,adds_nodes,adds_nodes,pieces,
      Nat.add_mul,Nat.add_mul,Nat.one_mul]
    unfold j at *
    omega

def budget (m t : Nat) := (2*m+1)*(3*(t+1)+2)

theorem number_nodes {q : Shape E} (h : q.Trim) :
    (number f q).nodes ≤ budget q.rows.length (q.width f) := by
  have room : capacity f [] q ≤ q.width f + 1 := by unfold width; omega
  exact Nat.le_trans (build_nodes f q [] _ room) (Nat.mul_le_mul_right _ (pieces_count h).1)

end URMSeparator.Slots

namespace URMBitRun.Graph
open URMSeparator

structure Plan where
  tail : Packet.Bits
  p : Nat
  w : Nat
  width : Nat
  tree : Slots.Tree width (Row p w)

def plan (bits : Packet.Bits) : Option Plan :=
  (fromBits bits).map fun a =>
    ⟨a.tail,a.p,a.w,a.tree.width names,Slots.number names a.tree⟩

/-- Width, node count and validity refer to the same executable output.
The file may have repeated occurrences. Graph simplicity is a separate
promise needed by the unique-matching interpretation. -/
theorem planned {p w : Nat} (es : List (Row p w)) (tail : Packet.Bits) :
    let t := Build.treewidth names es
    ∃ (k : Nat) (d : Slots.Tree k (Row p w)) (rs : List (Row p w)) (v : Slots.Region),
      plan (packet es ++ tail) = some ⟨tail,p,w,k,d⟩ ∧
      k ≤ 4*(t+1) ∧ d.nodes ≤ Slots.budget es.length k ∧ rs.Perm es ∧
      Slots.Legal names d (fun _ => 0) (Slots.mem []) v rs := by
  obtain ⟨n,k,q,eq,_,_,_,trim,perm,width⟩ := specification es tail
  have nodes := Slots.number_nodes names trim
  rw [perm.length_eq] at nodes
  exact ⟨_,_,_,_,by rw [plan,eq]; rfl,width,nodes,perm,Slots.number_ok names q⟩

end URMBitRun.Graph

#print axioms URMSeparator.Slots.pieces_count
#print axioms URMSeparator.Slots.build_nodes
#print axioms URMSeparator.Slots.number_nodes
#print axioms URMBitRun.Graph.planned
