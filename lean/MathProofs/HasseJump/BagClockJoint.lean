import MathProofs.HasseJump.BagClockWidth

/-! # From a bounded tape computation to the simultaneous report

The only premise about a program concerns its behavior on consecutive
width questions. No cost-model witnesses, advice, graph decomposition,
or externally supplied padding occur in the premise.
-/

namespace HasseJump.Frontier.Exact.Incidence.Coded.Clock
open HasseTreedepth Param Transfer.Traversal

/-- By the time limit, a correct yes or no state has been reached.
The underlying prefix and preceding source are absent from the tape. -/
def Solves (quadratic : Bool) (p : Program) (d : ℕ) : Prop :=
  ∀ q : Growth.Input, ∃ j ≤ ticks quadratic d q.val,
    (run p j (word q.val)).1 ≤ 1 ∧
      ((run p j (word q.val)).1 = 1 ↔ TreewidthLE (HasseAdj q.val.2.val.code.rel) q.val.1)

variable {quadratic : Bool} {p : Program} {d : ℕ} {M : CostModel}

theorem answers (ok : Solves quadratic p d) :
    Growth.Answers (fun q => reply quadratic p d q.val) := by
  intro q
  obtain ⟨j,le,stop,spec⟩ := ok q
  have eq := stable p j (word q.val) stop (ticks quadratic d q.val - j)
  rw [Nat.add_sub_of_le le] at eq
  change accepts p (ticks quadratic d q.val) (word q.val) = true ↔ _
  rw [accepts,decide_eq_true_eq,eq,spec,Growth.actual_iff]

theorem consecutive_time (quadratic : Bool) (p : Program) (d : ℕ) :
    ∃ t, M.Runs (fun q : Growth.Input => reply quadratic p d q.val) t ∧
      PolyIn t (fun q => scale quadratic q.val.1 + csize q) := by
  obtain ⟨_,pre,hp⟩ := (Growth.pts_question (M := M)).1
  obtain ⟨_,test,ht⟩ := reply_time (M := M) quadratic p d
  have raw : PolyIn (fun q : Growth.Input => csize q) (fun q => scale quadratic q.val.1 + csize q) :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  exact ⟨_,M.comp pre test,(PolyIn.comp (f := id) hp raw).add
    (PolyIn.comp (f := fun q : Growth.Input => q.val) ht PolyIn.self)⟩

theorem consecutive_fpt (ok : Solves quadratic p d) : FPT M Growth.problem := by
  obtain ⟨_,test,ht⟩ := consecutive_time (M := M) quadratic p d
  exact Growth.problem_of_time (b := scale quadratic) (answers ok) test ht

theorem residual_fpt (K : ℕ) (ok : Solves quadratic p d) : FPT M (Growth.tail K) :=
  Growth.to_tail K (consecutive_fpt ok)

theorem decision_time (ok : Solves quadratic p d) :
    ∃ t, M.Runs (Growth.decideAll (answers ok)) t ∧
      PolyIn t (fun q => scale quadratic (max 2 q.1) + csize q) := by
  obtain ⟨_,test,ht⟩ := consecutive_time (M := M) quadratic p d
  exact Growth.decision_time (answers ok) (scale_mono quadratic) test ht

theorem decision_ok (ok : Solves quadratic p d) : Correct (Growth.decideAll (answers ok)) :=
  fun k _ Q => Growth.decideAll_iff (answers ok) (k,Q)

def report (ok : Solves quadratic p d) : Poset → Solution :=
  Writer.joint (Growth.decideAll (answers ok))

theorem report_spec (ok : Solves quadratic p d) (P : Poset) :
    let s := report ok P
    verdict P s = (true,true) ∧ s.1 = jumpResult P ∧
      s.2.2.1 = treewidth (HasseAdj P.code.rel) ∧ s.2.2.2.length = 2*P.code.N+1 ∧
      ∀ a : Solution, solutionBit P a = true → s.1.1 ≤ a.1.1 ∧ s.2.2.1 ≤ a.2.2.1 :=
  Writer.joint_spec (decision_ok ok) P

theorem jump_budget (quadratic : Bool) (w : ℕ) :
    Q (universeIndex w) + 1 ≤ (scale quadratic w)^73 := by
  apply (width_factor w).trans
  cases quadratic
  · change (w+2)^(73*(w+1)) ≤ ((w+2)^(w+1))^73
    rw [← pow_mul,Nat.mul_comm 73]
  · have h : w+2 ≤ 2^(w+1) := Nat.lt_two_pow_self
    apply (Nat.pow_le_pow_left h _).trans
    change (2^(w+1))^(73*(w+1)) ≤ (2^((w+1)^2))^73
    rw [← pow_mul,← pow_mul,show (w+1)*(73*(w+1)) = (w+1)^2*73 by ring]

theorem report_time (ok : Solves quadratic p d) :
    ∃ t, M.Runs (report ok) t ∧
      PolyIn t (fun P => scale quadratic (treewidth (HasseAdj P.code.rel)) + P.code.N) := by
  have mono : Monotone (fun i => scale quadratic (max 2 i)) :=
    fun _ _ h => scale_mono quadratic (max_le_max le_rfl h)
  obtain ⟨_,test,ht⟩ := decision_time (M := M) ok
  obtain ⟨t,r,h⟩ := Writer.joint_time (decision_ok ok) mono test ht
  let s := fun P : Poset => scale quadratic (treewidth (HasseAdj P.code.rel)) + P.code.N
  have self : PolyIn s s := PolyIn.self
  have power : PolyIn (fun P => s P ^ 73) s :=
    ⟨1,73,fun P => by rw [one_mul]; exact Nat.pow_le_pow_left (Nat.le_succ _) _⟩
  refine ⟨t,r,PolyIn.comp (f := id) h
    ((power.add ((PolyIn.const (scale quadratic 2)).add self)).mono fun P => ?_)⟩
  let w := treewidth (HasseAdj P.code.rel)
  have b := (jump_budget quadratic w).trans
    (Nat.pow_le_pow_left (show scale quadratic w ≤ s P from Nat.le_add_right _ _) _)
  change Q (universeIndex w) + (scale quadratic (max 2 w) + P.code.N) ≤
    s P ^ 73 + (scale quadratic 2 + (scale quadratic w + P.code.N))
  rcases le_total 2 w with hi | lo
  · rw [max_eq_right hi]
    omega
  · rw [max_eq_left lo]
    omega

theorem joint (ok : Solves quadratic p d) : Growth.Joint M :=
  Writer.from_decision (Growth.to_decision (consecutive_fpt ok))

end HasseJump.Frontier.Exact.Incidence.Coded.Clock
