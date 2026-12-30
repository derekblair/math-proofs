import MathProofs.HasseJump.BagBlocksSuffix
import MathProofs.HasseJump.BagMinimum

/-! # Exact minimum width and a joint report using the component table -/

namespace HasseJump.Frontier.Exact.Blocks
open HasseTreedepth Param Finset BagTree Transfer.Traversal

variable (P : Poset)

def searchAt (k : ℕ) : Tape := pick (shortBit P k) (table P k (P.code.N+1))

def reject (k : ℕ) := !(shortBit P k (searchAt P k))

def least := ((List.range P.code.N).filter (reject P)).length

def bestTape : ℕ × Tape := (least P,searchAt P (least P))

theorem searchAt_iff (k : ℕ) :
    shortBit P k (searchAt P k) = true ↔ treewidth (HasseAdj P.code.rel) ≤ k := by
  refine ⟨fun ok => (treewidth_le_iff P k).mpr ⟨_,ok⟩,fun le => ?_⟩
  have all : suffix P 0 = univ := by ext x; simp [mem_suffix]
  have h := (shortBit_iff P k).mp ((treewidth_le_iff P k).mp le)
  obtain ⟨T,m,w⟩ := suffix_present P h P.code.N 0 (P.code.N+1) (by simp) (by simp [all])
  rw [all] at w
  refine pick_pass m ?_
  rw [shortBit,Bool.and_eq_true,decide_eq_true_eq,within_iff]
  exact ⟨by simpa using w.length,T,rfl,by simpa using w.full,w.small⟩

theorem least_eq : least P = treewidth (HasseAdj P.code.rel) := by
  rw [← leastWidth_eq P,least,leastWidth]
  refine congrArg List.length (List.filter_congr fun k _ => Bool.eq_iff_iff.mpr ?_)
  rw [reject,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,searchAt_iff,not_le,fails_iff]

theorem bestTape_spec :
    let a := bestTape P
    a.1 = treewidth (HasseAdj P.code.rel) ∧ a.2.length = 2*P.code.N+1 ∧
      width a.2 = a.1 ∧ ∃ T : BagTree (Fin P.code.N),
        readFin P.code.N a.2 = some T ∧ BagTree.Valid (HasseAdj P.code.rel) T a.1 := by
  let a := bestTape P
  have eq : a.1 = treewidth (HasseAdj P.code.rel) := least_eq P
  have ok : shortBit P a.1 a.2 = true := (searchAt_iff P a.1).mpr eq.ge
  rw [shortBit,Bool.and_eq_true,decide_eq_true_eq,within_iff] at ok
  obtain ⟨len,T,code,valid⟩ := ok
  have le : width a.2 ≤ a.1 := by rw [code,width_le]; exact valid.small
  have valid' : BagTree.Valid (HasseAdj P.code.rel) T (width a.2) :=
    ⟨valid.full,(width_le Fin.val T _).mp (congrArg width code).ge⟩
  have lo : a.1 ≤ width a.2 := eq.le.trans
    (Nat.sInf_le (s := {t | TreewidthLE (HasseAdj P.code.rel) t}) valid'.treewidth)
  exact ⟨eq,len,le_antisymm le lo,T,(readFin_iff _ T).mpr code,valid⟩

def joint : Solution := (jumpResult P,guess P.code,bestTape P)

theorem joint_spec :
    let s := joint P
    verdict P s = (true,true) ∧ s.1 = jumpResult P ∧
      s.2.1 = guess P.code ∧ s.2.2.1 = treewidth (HasseAdj P.code.rel) ∧
      s.2.2.2.length = 2*P.code.N+1 := by
  obtain ⟨eq,len,measured,T,read,valid⟩ := bestTape_spec P
  have hi := (decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1
  have ok : solutionBit P (joint P) = true := by
    rw [solutionBit,Bool.and_eq_true,reportBit_iff]
    exact ⟨jumpResult_checked P,⟨measured,T,(readFin_iff _ T).mp read,valid⟩,
      ⟨(guess_spec P).1.trans eq.ge,eq.le.trans hi,len.le⟩,rfl⟩
  refine ⟨?_,rfl,rfl,eq,len⟩
  rw [verdict_eq,ok]
  have same : (joint P).1.1 = (solution P).1.1 := rfl
  rw [decide_eq_true same] <;> rfl

end HasseJump.Frontier.Exact.Blocks
