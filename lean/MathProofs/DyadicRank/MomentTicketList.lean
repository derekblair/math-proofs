import MathProofs.DyadicRank.MomentTicketVolume
import MathProofs.DyadicRank.MomentWireBlock

/-! List each Cartesian product before taking images. A vertex
can therefore occur several times under one key. The wire retains
all occurrences and consumes exactly three fields per occurrence. -/
noncomputable section
namespace DyadicRank.MomentTicket
open Finset
open Arena (Word)
open Batch (bits lt_two_pow)
open MomentTwin (Plan)
open MomentWire (Cells Code word stream pull)
open Route (Input)
open Sieve.Pinned (sources)
variable {n : ℕ}

def emitAt (P : Plan n) (N : Input n) (a : Fin n) : List (Ticket n) :=
  let L := incoming P N a
  let R := outgoing P N a
  (((L ×ˢ R).toList.map fun t => (t,a)) ++
    ((sources N a ×ˢ R).toList.map fun z => ((P.left z.1,z.2),z.1))) ++
    ((L ×ˢ (N a).toFinset).toList.map fun z => ((z.1,P.right z.2),z.2))

def emit (P : Plan n) (N : Input n) := (List.finRange n).flatMap (emitAt P N)

theorem emit_length (P : Plan n) (N : Input n) : (emit P N).length = issues P N := by
  have h (xs : List (Fin n)) : (xs.flatMap (emitAt P N)).length =
      (xs.map fun a => (emitAt P N a).length).sum := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,ih]
  rw [emit,h,← List.sum_toFinset _ (List.nodup_finRange n),Sieve.Pinned.Discovery.ids,issues]
  refine sum_congr rfl fun a _ => ?_
  simp only [emitAt,List.length_append,List.length_map,length_toList,card_product]
  rw [Nat.mul_comm (incoming P N a).card (N a).toFinset.card]

theorem emit_toFinset (P : Plan n) (N : Input n) : (emit P N).toFinset = tickets P N := by
  ext z
  simp only [List.mem_toFinset,emit,List.mem_flatMap,List.mem_finRange,tickets,mem_biUnion,
    mem_univ,emitAt,batch,List.mem_append,List.mem_map,mem_toList,mem_union,mem_image]

abbrev Record (n : ℕ) := (Word (bits n) × Word (bits n)) × Word (bits n)

def fields (n : ℕ) : Code (Record n) :=
  let c := word (bits n)
  (c.pair c).pair c

def field (x : Fin n) : Word (bits n) := ⟨x.val,x.isLt.trans (lt_two_pow n)⟩

def record (z : Ticket n) : Record n := ((field z.1.1,field z.1.2),field z.2)

def restore (z : Record n) : Option (Ticket n) :=
  if h : z.1.1.val < n ∧ z.1.2.val < n ∧ z.2.val < n then
    some ((⟨z.1.1.val,h.1⟩,⟨z.1.2.val,h.2.1⟩),⟨z.2.val,h.2.2⟩)
  else none

theorem restore_record (z : Ticket n) : restore (n := n) (record z) = some z := by
  rw [restore,dite_eq_left (show (record z).1.1.val < n ∧ (record z).1.2.val < n ∧
    (record z).2.val < n from ⟨z.1.1.isLt,z.1.2.isLt,z.2.isLt⟩)] <;> rfl

def wire (P : Plan n) (N : Input n) := stream (fields n) ((emit P N).map record)

theorem wire_length (P : Plan n) (N : Input n) :
    (wire P N).length = issues P N * (3*bits n) := by
  rw [wire,MomentWire.stream_size,List.length_map,emit_length]
  change issues P N * (bits n + bits n + bits n) = _
  ring

def readWire (n m : ℕ) (s : Cells) :=
  let u := pull (fields n) m s
  (u.1.filterMap (restore (n := n)),u.2)

theorem read_wire (P : Plan n) (N : Input n) (s : Cells) :
    readWire n (issues P N) (wire P N ++ s) = (emit P N,s) := by
  have h := MomentWire.pull_stream (fields n) ((emit P N).map record) s
  rw [List.length_map,emit_length] at h
  have he (xs : List (Ticket n)) : (xs.map record).filterMap (restore (n := n)) = xs := by
    induction xs with
    | nil => rfl
    | cons z xs ih => simp only [List.map_cons,List.filterMap_cons,restore_record,ih]
  simp only [readWire,wire,h,he]

end DyadicRank.MomentTicket
