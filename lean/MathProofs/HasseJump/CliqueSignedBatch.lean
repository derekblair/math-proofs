import MathProofs.HasseJump.CountPreparationTime
import MathProofs.HasseJump.VertexOrder

/-! # Checked queries for signed optima, sharing one separator template

Words for selections use the square of the numbered vertex set in
row-major order. A batch can mix prefix, matrix and index requests.
-/

namespace HasseJump.Clique.Biclique
open HasseTreedepth Param CountProgram
open Targets (Source Weights signed template)
open Binary (Word value pairs)
open SignedDecisions (Selection bit winners)

abbrev Packet := PosetCode × Guarded.Template
abbrev Batch := List Word × List Word × List Word
abbrev Output := Bool × Word × List ℕ

def pack (x : Source) : Packet := (x.1.code,template x.1 x.2)

def area (q : Packet) := q.1.N * q.1.N

def ask (q : Packet) (p : Word) :=
  bif decide (p.length ≤ area q) then Guarded.count q.2 p else []

def member (q : Packet) (z : Word) :=
  decide (z.length = area q) && !(BinaryIndex.leBits (Guarded.count q.2 z) [])

def rank (q : Packet) (z : Word) : Bool × Word :=
  bif member q z then (true,(Guarded.index q.2 false z).2) else (false,[])

def valid (q : Packet) (i : Word) := !(BinaryIndex.leBits (Guarded.count q.2 []) i)

def seek (q : Packet) (i : Word) : Output :=
  bif valid q i then
    let z := (Guarded.index q.2 true i).1
    (true,z,Refinement.finish q.1 z)
  else (false,[],[])

def reply (q : Packet) (b : Batch) :=
  (b.1.map (ask q),b.2.1.map (rank q),b.2.2.map (seek q))

def run (x : Source × Batch) := reply (pack x.1) x.2

def square {n : ℕ} (S : Selection (Fin n)) := (pairs n).map fun e => bit e S

noncomputable def family (P : Poset) (w : Weights) :=
  winners (signed P.code.N w) P.code.rel

variable (P : Poset) (w : Weights)

theorem ask_value (p : Word) (h : p.length ≤ P.code.N * P.code.N) :
    value (ask (pack (P,w)) p) =
      (PrefixRank.fiber bit (family P w) ((pairs P.code.N).zip p).reverse).card := by
  have size : p.length ≤ area (pack (P,w)) := h
  rw [ask,decide_eq_true size,Bool.cond_true]
  exact Targets.count_template P w p h

theorem too_long (p : Word) (h : P.code.N * P.code.N < p.length) :
    ask (pack (P,w)) p = [] := by
  have no : ¬ p.length ≤ area (pack (P,w)) := not_le.mpr h
  rw [ask,decide_eq_false no,Bool.cond_false]

private theorem whole {n : ℕ} (S : Selection (Fin n)) (es : List (Fin n × Fin n))
    (z : Word) (len : z.length = es.length) :
    PrefixRank.accepts bit (es.zip z).reverse S ↔ z = es.map fun e => bit e S := by
  simp only [PrefixRank.accepts,List.mem_reverse]
  induction es generalizing z with
  | nil => cases z <;> simp_all
  | cons e es ih =>
    cases z with
    | nil => simp at len
    | cons b z =>
      have tail : z.length = es.length := Nat.succ.inj len
      rw [List.zip_cons_cons,List.forall_mem_cons,List.map_cons,List.cons.injEq,ih z tail]
      exact and_congr eq_comm Iff.rfl

theorem member_iff (z : Word) :
    member (pack (P,w)) z = true ↔ ∃ S ∈ family P w, z = square S := by
  change (decide (z.length = P.code.N * P.code.N) &&
    !(BinaryIndex.leBits (Guarded.count (template P w) z) [])) = true ↔ _
  rw [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    BinaryIndex.leBits_iff,not_le]
  by_cases len : z.length = P.code.N * P.code.N
  · have eq : z.length = (pairs P.code.N).length := len.trans (pairs_length _).symm
    rw [and_iff_right len,Targets.count_template P w z len.le]
    change 0 < (PrefixRank.fiber bit (family P w) ((pairs P.code.N).zip z).reverse).card ↔ _
    rw [Finset.card_pos]
    constructor
    · rintro ⟨S,m⟩
      obtain ⟨win,h⟩ := (PrefixRank.mem_fiber _ _).mp m
      exact ⟨S,win,(whole S _ _ eq).mp h⟩
    · rintro ⟨S,win,h⟩
      exact ⟨S,(PrefixRank.mem_fiber _ _).mpr ⟨win,(whole S _ _ eq).mpr h⟩⟩
  · refine iff_of_false (fun h => len h.1) ?_
    rintro ⟨S,_,rfl⟩
    exact len (by rw [square,List.length_map,pairs_length])

theorem valid_iff (i : Word) :
    valid (pack (P,w)) i = true ↔ value i < (family P w).card := by
  have total : value (Guarded.count (template P w) []) = (family P w).card := by
    rw [Targets.count_template P w [] (Nat.zero_le _)]
    simp [family,PrefixRank.fiber_nil]
  change (!(BinaryIndex.leBits (Guarded.count (template P w) []) i)) = true ↔ _
  rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,BinaryIndex.leBits_iff,total,not_le]

end HasseJump.Clique.Biclique
