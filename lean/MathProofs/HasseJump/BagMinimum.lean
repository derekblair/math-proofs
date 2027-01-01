import MathProofs.HasseJump.BagTableProof
import MathProofs.HasseJump.SolutionLeast

/-! # Computing the least width and returning a minimizing tape

Count failed allowances, then retrieve the tape at that count. The
result uses the same report format and guess as the automatic solver.
-/

namespace HasseJump.Frontier.Exact
open HasseTreedepth Param Finset BagTree Transfer.Traversal

variable (P : Poset)

def fails (k : ℕ) := !(shortBit P k (probe P k))

def leastWidth := ((List.range P.code.N).filter (fails P)).length

def minimum : ℕ × Tape := (leastWidth P,probe P (leastWidth P))

theorem fails_iff (k : ℕ) : fails P k = true ↔ k < treewidth (HasseAdj P.code.rel) := by
  rw [fails,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,probe_iff,not_le]

theorem leastWidth_eq : leastWidth P = treewidth (HasseAdj P.code.rel) := by
  let G := HasseAdj P.code.rel
  have upper : treewidth G ≤ P.code.N := by
    have h := treewidthLE_of_treedepth (treedepthLE_card G)
    exact (Nat.sInf_le (s := {t | TreewidthLE G t}) h).trans
      (by rw [Fintype.card_fin]; exact Nat.sub_le _ _)
  have cuts : (Finset.range P.code.N).filter (fun k => fails P k = true) =
      Finset.range (treewidth G) := by
    ext k
    rw [mem_filter,mem_range,mem_range,fails_iff]
    exact ⟨And.right,fun lt => ⟨lt.trans_le upper,lt⟩⟩
  rw [leastWidth,← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range),
    List.toFinset_filter,List.toFinset_range,cuts,Finset.card_range]

theorem minimum_spec :
    let a := minimum P
    a.1 = treewidth (HasseAdj P.code.rel) ∧ a.2.length = 2*P.code.N+1 ∧
      width a.2 = a.1 ∧ ∃ T : BagTree (Fin P.code.N),
        readFin P.code.N a.2 = some T ∧ BagTree.Valid (HasseAdj P.code.rel) T a.1 := by
  let a := minimum P
  have eq : a.1 = treewidth (HasseAdj P.code.rel) := leastWidth_eq P
  have ok : shortBit P a.1 a.2 = true := (probe_iff P a.1).mpr eq.ge
  rw [shortBit,Bool.and_eq_true,decide_eq_true_eq,within_iff] at ok
  obtain ⟨len,T,code,valid⟩ := ok
  have le : width a.2 ≤ a.1 := by rw [code,width_le]; exact valid.small
  have valid' : BagTree.Valid (HasseAdj P.code.rel) T (width a.2) :=
    ⟨valid.full,(width_le Fin.val T _).mp (congrArg width code).ge⟩
  have lo : a.1 ≤ width a.2 := eq.le.trans
    (Nat.sInf_le (s := {t | TreewidthLE (HasseAdj P.code.rel) t}) valid'.treewidth)
  exact ⟨eq,len,le_antisymm le lo,T,(readFin_iff _ T).mpr code,valid⟩

def optimal : Solution := (jumpResult P,guess P.code,minimum P)

theorem optimal_checked : solutionBit P (optimal P) = true := by
  obtain ⟨eq,len,measured,T,read,valid⟩ := minimum_spec P
  have hi := (decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1
  rw [solutionBit,Bool.and_eq_true,reportBit_iff]
  exact ⟨jumpResult_checked P,⟨measured,T,(readFin_iff _ T).mp read,valid⟩,
    ⟨(guess_spec P).1.trans eq.ge,eq.le.trans hi,len.le⟩,rfl⟩

theorem optimal_spec :
    let s := optimal P
    verdict P s = (true,true) ∧
      (∃ v ∈ minJumpExts (R := P.code.rel) univ,
        s.1.2 = v.map Fin.val ∧ s.1.1 = jumps (R := P.code.rel) v) ∧
      s.2.2.1 = treewidth (HasseAdj P.code.rel) ∧ s.2.2.2.length = 2*P.code.N+1 ∧
      ∀ a : Solution, solutionBit P a = true → s.1.1 ≤ a.1.1 ∧ s.2.2.1 ≤ a.2.2.1 := by
  have ok := optimal_checked P
  have eq := (minimum_spec P).1
  refine ⟨?_,(solutionBit_optimal P ok).mp rfl,eq,(minimum_spec P).2.1,?_⟩
  · rw [verdict_eq,ok]
    have same : (optimal P).1.1 = (solution P).1.1 := rfl
    rw [decide_eq_true same] <;> rfl
  · intro a ha
    have bounds := solutionBit_bounds P ha
    exact ⟨bounds.1,eq.le.trans bounds.2.2⟩

end HasseJump.Frontier.Exact
