import MathProofs.PolyspacePoset.StreamEnds

/-! One controller for all dimensions. Every input order on the
given labels has the same initial task list. -/
namespace PolyspacePoset.Store
open Machine Serial

variable {n a : ℕ} {p : Machine.Matrix n}

def maxDepth (n : ℕ) := endDepth n+n+1

theorem depth_poly : Poly maxDepth := by
  have s := ((Poly.var.mul ((Poly.var.add .var).add (.const 4))).add (.const 1))
  exact ((((s.add .var).add (.const 2)).add (Poly.var.add (.const 2))).add .var).add (.const 1)

theorem outer_probe (j : ℕ) (l : DomainList p) (sl : l.length ≤ n) :
    Simulates expand (endDepth n) ((ScanKind.outer j).probe l a) (cutCode l (indicator n j) a) ∧
      Productive (cutCode l (indicator n j) a) := by
  have h := (embed_ok (loadWord n a)).pairOp false n (left_stream j l sl)
  exact ⟨((h _).returning _ _ _).switched _ _ (block_ok _),productive_switch _ _ _ _⟩

theorem bins_stream (p : Machine.Matrix n) (js : List ℕ) :
    Matches expand (maxDepth n) (binPackets p js)
      (vectorWords n (fun j => passCode p (indicator n j)) js) := by
  induction js with
  | nil => exact fun _ => block_ok _
  | cons j js ih =>
    intro b
    have h := open_stream (a := b) (.outer j) (fun l => cutCode l (indicator n j) b)
      (outer_probe j) (numbered p) (constant n 0 b)
    exact h.1.seq (ih _)

def stream (n : ℕ) (m : Memory) :=
  (mainPacket (shape n)).exec (drive expand (maxDepth n)) m

theorem stream_agrees (n : ℕ) (m : Memory) :
    Accounts (maxDepth n) (stream n m) (run (jumpProgram n) m) := by
  have h := (bins_stream (shape n) (List.range (n+1)) (n*n)).seq
    (block_ok (readCode n (n*n) (outBase n)))
  exact h _ le_rfl m

def streamRate (n : ℕ) := (maxDepth n+1)*bitFactor n

theorem stream_rate_poly : Poly streamRate := (depth_poly.add (.const 1)).mul factor_bound

theorem stream_execution (n : ℕ) [PartialOrder (Point (shape n))] [DecidableLT (Point (shape n))]
    (m : Memory) (pm : Reads false m (shape n)) :
    let r := stream n m
    let E := extensions (numbered (shape n)).toFinset
    let b := outBase n
    let j := readBinary (sample r.out.mem (b+digits n) (n+1))
    r.complete = true ∧ readBinary (sample r.out.mem b (digits n)) = E.card ∧
      (∃ x ∈ E, jumps x = j) ∧ (∀ x ∈ E, j ≤ jumps x) ∧
      ((r.calls+r.out.ticks : ℕ) : ℚ) ≤ streamRate n * (24889/10000 : ℚ)^n ∧
      r.out.top ≤ dataSpace n := by
  obtain ⟨e,c,z⟩ := stream_agrees n m
  obtain ⟨x,y,u,t,s,_⟩ := bit_execution.2.2 n m pm
  dsimp only
  rw [e]
  refine ⟨z,x,y,u,?_,s⟩
  have w := Nat.add_le_add_right c (run (jumpProgram n) m).ticks
  rw [← Nat.succ_mul] at w
  calc
    _ ≤ ((maxDepth n+1 : ℕ) : ℚ) * (run (jumpProgram n) m).ticks := by exact_mod_cast w
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left t (by positivity :
        (0:ℚ) ≤ (↑(maxDepth n+1 : ℕ) : ℚ))).trans
      unfold streamRate
      push_cast
      exact (mul_assoc ..).symm.le

end PolyspacePoset.Store
