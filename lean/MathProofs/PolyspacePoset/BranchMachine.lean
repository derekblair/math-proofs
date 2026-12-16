import MathProofs.PolyspacePoset.BranchInput

/-! A fixed controller for dispatch. When the selector
halts, its empty bank and consumed input can be reused. The
A branch transfers one bit per step to the interpreter. The
stream entry exposes the remaining stack to the traversal. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

inductive Dispatch (d p : Device) where
  | choosing (z : Engine d)
  | copying (dim : Strip) (src : Source) (acc : Strip)
  | counting (s : Linked p)
  | weighted (dim : Strip) (src : Source)

variable {d p : Device}

def goTo (dim : Strip) : Source → Dispatch d p
  | .bit true::q => .copying dim q []
  | q => .weighted dim q.tail

def dispatchStep : Dispatch d p → Dispatch d p
  | .choosing z =>
    match command z with
    | none => goTo z.dim z.out
    | some _ => .choosing (engineStep z)
  | .copying dim [] r => .counting (.live dim (.run (ready [.request] r)))
  | .copying dim (m::q) r => .copying dim q (unpackMark m::r)
  | .counting s => .counting (linkedStep s)
  | .weighted dim src => .weighted dim src

def dispatchSize : Dispatch d p → ℕ
  | .choosing z => engineBits z+2
  | .copying dim src acc => dim.length+4*src.length+4*acc.length+2
  | .counting s => linkedBits s+2
  | .weighted dim src => dim.length+4*src.length+2

def dispatcher (d p : Device) : System (Dispatch d p) :=
  ⟨dispatchStep,dispatchSize,fun _ => True⟩

theorem goto_size (dim : Strip) (q : Source) :
    dispatchSize (d := d) (p := p) (goTo dim q) ≤ dim.length + 4*q.length+2 := by
  unfold goTo
  split <;> simp only [dispatchSize,List.length_cons,List.length_nil,List.length_tail] <;> omega

theorem dispatch_halt {z : Engine d} {w : ℕ} (h : engineBits z+2 ≤ w)
    (c : command z = none) :
    Flight (dispatcher d p) w 1 (.choosing z) (goTo z.dim z.out) := by
  refine Flight.one h trivial ?_ ?_
  · simp only [dispatcher,dispatchStep,c]
  · apply (goto_size _ _).trans
    unfold engineBits at h
    omega

theorem dispatch_ready {z : Engine d} {w i : ℕ} (c : command (engineStep^[i] z) = none)
    (h : ∀ j ≤ i, engineBits (engineStep^[j] z)+2 ≤ w) :
    let y := engineStep^[i] z
    Flight (dispatcher d p) w (i+1) (.choosing z) (goTo y.dim y.out) := by
  induction i generalizing z with
  | zero => exact dispatch_halt (h 0 le_rfl) c
  | succ i ih =>
    dsimp only
    rw [Function.iterate_succ_apply] at c ⊢
    have b : ∀ j ≤ i, engineBits (engineStep^[j] (engineStep z))+2 ≤ w := by
      intro j hj
      rw [← Function.iterate_succ_apply]
      exact h _ (Nat.succ_le_succ hj)
    cases e : command z with
    | none =>
      have f : engineStep z = z := by rw [engineStep,e]
      rw [f,Function.iterate_fixed f]
      exact (dispatch_halt (h 0 (Nat.zero_le _)) e).more (by omega)
    | some cmd =>
      have g : Flight (dispatcher d p) w 1 (.choosing z) (.choosing (engineStep z)) := by
        refine Flight.one (h 0 (Nat.zero_le _)) trivial ?_ (b 0 (Nat.zero_le _))
        simp only [dispatcher,dispatchStep,e]
      exact (g.trans (ih c b)).more (by omega)

end PolyspacePoset.Store.Physical.Builder
