import MathProofs.DyadicRank.WalkFormula
import MathProofs.DyadicRank.ProgramLayout

/-! The discovered order has the same measured capacity and setup fee.
Count one logical record per tree node and one list cell per pair. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery
open Finset Tape.Ram
open Route (Input)
variable {n p : ℕ} {N : Input n} {js : List (Job n)}

def nodes : Expr n p → ℕ
  | .lit _ | .leaf _ => 1
  | .node _ a b => nodes a + nodes b + 1

def treeSpace (fs : List (Expr n p)) := (fs.map nodes).sum + fs.length

theorem nodes_le (f : Expr n p) : nodes f ≤ f.size := by
  induction f with
  | lit _ => exact le_rfl
  | leaf _ => exact Nat.le_succ 1
  | node _ _ _ ha hb => exact Nat.succ_le_succ (Nat.add_le_add ha hb)

theorem Covers.space (h : Covers N p js) :
    treeSpace (trees p js) ≤ steps N p + (eligible N p).card := by
  have he : ((trees p js).map Tape.Formula.size).sum = steps N p :=
    h.fold Tape.Formula.size (fun _ _ e => e.length)
  have hl : (trees p js).length = (eligible N p).card := by
    rw [trees,List.length_map,h.count]
  have hs (fs : List (Expr n p)) : (fs.map nodes).sum ≤ (fs.map Tape.Formula.size).sum := by
    induction fs with
    | nil => exact le_rfl
    | cons f fs ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
      exact Nat.add_le_add (nodes_le f) ih
  exact Nat.add_le_add ((hs _).trans_eq he) hl.le

theorem Covers.depth (h : Covers N p js) :
    room id (trees p js) = programDepth N p := by
  have he (d : ℕ) : room id (trees p js) ≤ d ↔ programDepth N p ≤ d := by
    rw [room_iff,programDepth_iff]
    exact h.each (fun f => f.size < d) (fun _ _ e => by rw [e.length])
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

theorem Covers.bounds (h : Covers N p js) (f : Expr n p) (hf : f ∈ trees p js) :
    f.peak ≤ 3*p+1 ∧ f.size < programDepth N p ∧ SimpleFormula f := by
  have hl := (room_iff id (trees p js) (programDepth N p)).mp h.depth.le f hf
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
  have e := h.tree j hj
  exact ⟨e.offset.trans_le (segment_dims N p j.1).1,hl,e.literals (pair_simple N p j.1)⟩

def allocate (b : ℕ) (fs : List (Expr n p)) :=
  let u := measureParts (stackWidth n p) id fs
  let v := newStore (PairFile n p) b u.1
  (v.1,u.2+v.2)

theorem Covers.measure (h : Covers N p js) :
    let u := measureParts (stackWidth n p) id (trees p js)
    u.1.val = programDepth N p ∧ u.2 = measureFee N p := by
  let L := stackWidth n p
  have hd := h.depth.trans_lt ((programDepth_le N p).trans_lt (addresses n p).2)
  obtain ⟨hu,hc⟩ := measureParts_spec id (trees p js) (L := L) hd
  refine ⟨hu.trans h.depth,hc.trans ?_⟩
  have he := h.fold (fun f => (f.size+1)*L + (2*(L+1)+1))
    (fun _ _ e => by rw [e.length])
  dsimp only [id]
  rw [he,sum_add_distrib,← Finset.sum_mul,sum_add_distrib]
  simp [measureFee,steps,L,add_assoc]

theorem Covers.allocate_spec (h : Covers N p js) (b : ℕ) :
    let z := allocate b (trees p js)
    z.1.size = programDepth N p ∧ z.2 = setupFee b N p := by
  let u := measureParts (stackWidth n p) id (trees p js)
  obtain ⟨hu,hc⟩ := h.measure
  obtain ⟨hv,ht⟩ := newStore_spec (PairFile n p) b u.1
  refine ⟨hv.trans hu,congrArg₂ Nat.add hc ?_⟩
  rw [ht,addrBits_eq]
  exact congrArg (fun r => r * initRate b (regWidth n p) (stackWidth n p) +
    (stackWidth n p+1)) hu

end DyadicRank.Sieve.Pinned.Discovery
