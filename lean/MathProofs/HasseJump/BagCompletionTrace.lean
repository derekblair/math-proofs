import MathProofs.HasseJump.BagCompletionTrial

/-! # The ordered list of trials, including the rejected pairs -/

namespace HasseJump.Frontier.Exact.Completion
variable {V : Type}

def trials (ask : (V → V → Prop) → Bool) (G : V → V → Prop) :
    List (V × V) → List (V → V → Prop)
  | [] => []
  | p :: ps => joinPair G p ::
      trials ask (if ask (joinPair G p) then joinPair G p else G) ps

variable {ask other : (V → V → Prop) → Bool} {G : V → V → Prop} {ps : List (V × V)}

theorem trials_length (ask : (V → V → Prop) → Bool) (G : V → V → Prop)
    (ps : List (V × V)) : (trials ask G ps).length = ps.length := by
  induction ps generalizing G with
  | nil => rfl
  | cons p ps ih => rw [trials,List.length_cons,List.length_cons,ih]

theorem replay (same : ∀ J ∈ trials ask G ps, ask J = other J) :
    trials ask G ps = trials other G ps ∧ fill ask G ps = fill other G ps := by
  induction ps generalizing G with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    rw [trials] at same
    have first := same _ List.mem_cons_self
    let J := if ask (joinPair G p) then joinPair G p else G
    obtain ⟨traceEq,fillEq⟩ := ih (G := J) (fun H m => same H (List.mem_cons_of_mem _ m))
    rw [trials,trials,fill,fill,← first]
    exact ⟨congrArg (List.cons (joinPair G p)) traceEq,fillEq⟩

theorem trials_fit [Fintype V] {k : ℕ} (ok : Reliable ask k) (width : TreewidthLE G k) :
    ∀ J ∈ trials ask G ps, TreewidthLE J (k+1) := by
  induction ps generalizing G with
  | nil => simp [trials]
  | cons p ps ih =>
    rw [trials]
    intro H m
    rcases List.mem_cons.mp m with rfl | later
    · exact trial width p
    have fit : TreewidthLE (if ask (joinPair G p) then joinPair G p else G) k := by
      split
      · exact (ok _ (trial width p)).mp (by assumption)
      · exact width
    exact ih fit H later

end HasseJump.Frontier.Exact.Completion
