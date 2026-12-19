import MathProofs.PolyspacePoset.WriteTree

/-! Complete writer from a serialized local packet. Its input
length is bounded by the sum of the syntax and emitted sizes. -/
namespace PolyspacePoset.Store.Physical
open Machine Serial

variable {n k : ℕ} {p : Machine.Matrix n}

def rawCode : Code → Source
  | .done => [.empty]
  | .set i g => setSource i g
  | .seq a b => pairSource (rawCode a) (rawCode b)
  | .branch i a b => branchSource i (rawCode a) (rawCode b)

def raw : Chunk p → Source
  | .block c => rawCode c
  | .ask r => sendSource (putTask r)
  | .seq a b => pairSource (raw a) (raw b)
  | .branch i a b => branchSource i (raw a) (raw b)

theorem prints_code (c : Code) : Prints (rawCode c) (localTape c) := by
  induction c with
  | done => exact prints_empty
  | set i g => exact prints_set i g
  | seq _ _ a b => exact a.seq b
  | branch i _ _ a b => exact a.branch b i

theorem prints (c : Chunk p) : Prints (raw c) (emit c) := by
  induction c with
  | block c => exact prints_code c
  | ask r => exact prints_send _
  | seq _ _ a b => exact a.seq b
  | branch i _ _ a b => exact a.branch b i

theorem raw_code_length (c : Code) : (rawCode c).length ≤ 2*nodes c+(localTape c).length := by
  induction c with
  | done => exact Nat.le_add_right 1 1
  | set i g =>
    cases g <;> simp only [rawCode,nodes,localTape,setSource,gateSource,assign,wire,
      List.length_cons,List.length_append,List.length_nil,address_length,visit_length] <;> omega
  | seq _ _ _ _ | branch _ _ _ _ _ =>
    simp only [rawCode,nodes,localTape,pairSource,branchSource,List.length_cons,
      List.length_append,arms_length,address_length]
    omega

theorem raw_length (c : Chunk p) : (raw c).length ≤ 2*cells c+(emit c).length := by
  induction c with
  | block c => exact raw_code_length c
  | ask r =>
    simp only [raw,cells,emit,invoke_length,sendSource,List.length_cons,
      List.length_append,List.length_nil,List.length_map]
    omega
  | seq _ _ _ _ | branch _ _ _ _ _ =>
    simp only [raw,cells,emit,pairSource,branchSource,List.length_cons,
      List.length_append,arms_length,address_length]
    omega

theorem raw_size {c : Chunk p} (g : Legal k c) {u : ℕ} (h : cells c ≤ u) :
    (raw c).length ≤ 2*u+u*unitWidth n k :=
  (raw_length c).trans (Nat.add_le_add (Nat.mul_le_mul_left _ h)
    ((emitted_size g).trans (Nat.mul_le_mul_right _ h)))

theorem write_packet (c : Chunk p) :
    Writes (3*(raw c).length+1) (beginWrite (raw c)) (completed (emit c).reverse) := by
  have h := prints c [] [] []
  rw [List.append_nil,List.append_nil] at h
  exact h.trans (write_one rfl)

end PolyspacePoset.Store.Physical
