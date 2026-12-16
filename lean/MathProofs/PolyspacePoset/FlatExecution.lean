import MathProofs.PolyspacePoset.InstructionTape

/-! A small-step execution on the finite data store. No instruction
needs a stack of pending subprograms. The cost of representing the
read-only instruction tape and looking up its entries is separate. -/
namespace PolyspacePoset.Store

variable {k b ret : ℕ} {m : Memory} {rom : Tape} {p : Code}

theorem assembled_run (h : Pattern rom b (assemble p b ret)) (fit : (run p m).top ≤ k) :
    (pulse rom)^[(run p m).ticks] (some (state k (beginAt p b ret) m)) =
      some (state k ret (run p m).mem) := by
  induction p generalizing m b ret with
  | done => rfl
  | set i g => exact tick_set m h fit
  | seq p q ih jh =>
    rw [assemble] at h
    have next := h.right
    rw [assembled_length] at next
    obtain ⟨u,v⟩ := max_le_iff.mp fit
    simp only [run,beginAt]
    rw [Nat.add_comm,Function.iterate_add_apply,ih h.left u]
    exact jh next v
  | branch i p q ih jh =>
    rw [assemble] at h
    have next := h.tail.right
    rw [assembled_length] at next
    obtain ⟨u,v⟩ := max_le_iff.mp fit
    have step := tick_jump m h u
    simp only [run,beginAt]
    rw [Nat.add_comm 1,Function.iterate_succ_apply,show pulse rom (some (state k b m)) = _
      from step]
    cases e : m i <;> simp only [e,Bool.false_eq_true,ite_false,ite_true] at v ⊢
    · exact jh next v
    · exact ih h.tail.left v

def tape (p : Code) := assemble p 0 (lengthOf p)
def initial (p : Code) (k : ℕ) (m : Memory) := state k (beginAt p 0 (lengthOf p)) m

theorem finite_steps (fit : (run p m).top ≤ k) :
    (pulse (tape p))^[(run p m).ticks] (some (initial p k m)) =
      some (state k (tape p).length (run p m).mem) ∧
    tick (tape p) (state k (tape p).length (run p m).mem) = none := by
  constructor
  · rw [tape,assembled_length]
    exact assembled_run (fun _ _ => by rw [Nat.zero_add]) fit
  · simp [tick,state]

open Machine Serial

/-- Both output registers are now observed on the finite store
after the exact number of successful single-instruction steps. -/
theorem tape_execution (n : ℕ) [PartialOrder (Point (shape n))] [DecidableLT (Point (shape n))]
    (pm : Reads false m (shape n)) :
    let c := jumpProgram n
    let r := run c m
    let E := extensions (numbered (shape n)).toFinset
    let b := outBase n
    let j := readBinary (sample r.mem (b+digits n) (n+1))
    readBinary (sample r.mem b (digits n)) = E.card ∧
      (∃ x ∈ E, jumps x = j) ∧ (∀ x ∈ E, j ≤ jumps x) ∧
      (r.ticks : ℚ) ≤ bitFactor n * (24889/10000 : ℚ)^n ∧
      b+digits n+(n+1) ≤ dataSpace n ∧
      (pulse (tape c))^[r.ticks] (some (initial c (dataSpace n) m)) =
        some (state (dataSpace n) (tape c).length r.mem) ∧
      tick (tape c) (state (dataSpace n) (tape c).length r.mem) = none := by
  obtain ⟨x,y,z,t,top,_⟩ := bit_execution.2.2 n m pm
  refine ⟨x,y,z,t,?_,finite_steps top⟩
  unfold dataSpace readFee seekFee
  omega

end PolyspacePoset.Store
