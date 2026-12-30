import MathProofs.HasseJump.BagCompletionTrace
import MathProofs.HasseJump.BagIncidenceReport

/-! # The adaptive questions determine the entire report

Record the actual budget tests, omitting the two constant replies
and the fallback. Then record the pair trials in their scanning order.
-/

namespace HasseJump.Frontier.Exact.Incidence
open HasseTreedepth Param Completion Transfer.Traversal
noncomputable section

abbrev Request := ℕ × Poset

def record (P : Poset) (d : Oracle) (k : ℕ) : List Request :=
  ((List.range (min P.code.N k - 1)).map fun i => (i+2,query (Completion.base P))) ++
  ((trials (service d P.code.N k) (Completion.base P) (missing P)).map fun J => (k,query J))

def transcript (P : Poset) (d : Oracle) :=
  if Atoms.least P 1 ≤ 1 then [] else record P d (budget P (service d P.code.N))

private theorem start_le (f : ℕ → Bool) (n i : ℕ) : i ≤ seek f n i := by
  induction n generalizing i with
  | zero => exact le_rfl
  | succ n ih =>
    rw [seek]
    split
    · exact le_rfl
    · exact (Nat.le_succ _).trans (ih (i+1))

private theorem same_budget {f g : ℕ → Bool} (n i : ℕ)
    (same : ∀ j, i ≤ j → j < i+n → j ≤ seek f n i → f j = g j) :
    seek f n i = seek g n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have eq := same i le_rfl (by omega) (start_le f _ _)
    rw [seek,seek,← eq]
    split
    · rfl
    rename_i no
    apply ih
    intro j lo hi bound
    apply same j (by omega) (by omega)
    rw [seek,ite_eq_right no]
    exact bound

variable {P : Poset} {d d' : Oracle}

theorem same_report (agree : ∀ q ∈ transcript P d, d q.1 q.2 = d' q.1 q.2) :
    transcript P d = transcript P d' ∧ solve P d = solve P d' := by
  by_cases low : Atoms.least P 1 ≤ 1
  · simp [transcript,solve,low]
  let n := P.code.N
  let k := budget P (service d n)
  rw [transcript,ite_eq_right low] at agree
  change ∀ q ∈ record P d k, d q.1 q.2 = d' q.1 q.2 at agree
  have eq : k = budget P (service d' n) := by
    unfold k budget
    apply same_budget
    intro j _ hi stop
    change j ≤ k at stop
    change j < 0+(n+1) at hi
    by_cases lo : 2 ≤ j
    · rw [service,service,ite_eq_left lo,ite_eq_left lo]
      have m : (j,query (Completion.base P)) ∈ record P d k := by
        apply List.mem_append.mpr
        refine .inl (List.mem_map.mpr ⟨j-2,List.mem_range.mpr ?_,?_⟩)
        · change j-2 < min n k - 1
          omega
        · rw [Nat.sub_add_cancel lo]
      exact agree _ m
    simp [service,lo]
  have localEq : ∀ J ∈ trials (service d n k) (Completion.base P) (missing P),
      service d n k J = service d' n k J := by
    intro J m
    by_cases lo : 2 ≤ k
    · rw [service,service,ite_eq_left lo,ite_eq_left lo]
      have here : (k,query J) ∈ record P d k :=
        List.mem_append.mpr (.inr (List.mem_map.mpr ⟨J,m,rfl⟩))
      exact agree _ here
    simp [service,lo]
  obtain ⟨questions,result⟩ := Completion.replay localEq
  unfold k n at questions result
  have fixed : budget P (service d' P.code.N) = budget P (service d P.code.N) := eq.symm
  simp only [transcript,solve,ite_eq_right low,output,record,fixed,questions,result,and_self]

end
end HasseJump.Frontier.Exact.Incidence
