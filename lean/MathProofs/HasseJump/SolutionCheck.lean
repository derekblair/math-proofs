import MathProofs.HasseJump.BagReportCheck
import MathProofs.HasseJump.JumpWitnessCheck

/-! # The two numerical outputs on a common order

The received extension and the bags may both differ from the producer's
choices. Bound the size of every passing message, including one that
reports a feasible but suboptimal extension.
-/

namespace HasseJump.Frontier.Transfer.Traversal
open HasseTreedepth Param Finset

abbrev Solution := (ℕ × List ℕ) × BagReport

variable (P : Poset)

def solution : Solution := (jumpResult P,decompose P)

def solutionBit (s : Solution) : Bool := witnessBit P s.1 && reportBit P s.2

/-- The received message is specified without the producer or the
internal schedule. In particular, the last clause records every failure. -/
theorem solutionBit_iff (j : ℕ) (l : List ℕ) (t b : ℕ) (w : BagTree.Tape) :
    solutionBit P ((j,l),(t,b,w)) = true ↔
      (∃ v ∈ exts P.code.rel univ, l = v.map Fin.val ∧ j = jumps (R := P.code.rel) v) ∧
      (BagTree.width w = b ∧ ∃ T : BagTree (Fin P.code.N), w = BagTree.write Fin.val T ∧
        BagTree.Valid (HasseAdj P.code.rel) T b) ∧
      (t ≤ b ∧ b ≤ 5*(t+1) ∧ w.length ≤ 2*P.code.N+1) ∧
      probeAt P t = true ∧ ∀ i < t, probeAt P i ≠ true := by
  simp only [solutionBit,Bool.and_eq_true,witnessBit_iff,reportBit,bagsBit_iff,
    decide_eq_true_eq,firstBit,List.mem_range]

theorem solution_checked : solutionBit P (solution P) = true := by
  rw [solutionBit,Bool.and_eq_true]
  exact ⟨jumpResult_checked P,decompose_checked P⟩

theorem solutionBit_bounds {s : Solution} (h : solutionBit P s = true) :
    (solution P).1.1 ≤ s.1.1 ∧
    s.2.1 ≤ treewidth (HasseAdj P.code.rel) ∧ treewidth (HasseAdj P.code.rel) ≤ s.2.2.1 := by
  rw [solutionBit,Bool.and_eq_true] at h
  exact ⟨witnessBit_lower P h.1,reportBit_bounds P h.2⟩

/-- Also applies to a different optimal permutation supplied by the caller. -/
theorem solutionBit_optimal {s : Solution} (h : solutionBit P s = true) :
    s.1.1 = (solution P).1.1 ↔
      ∃ v ∈ minJumpExts (R := P.code.rel) univ,
        s.1.2 = v.map Fin.val ∧ s.1.1 = jumps (R := P.code.rel) v := by
  rw [solutionBit,Bool.and_eq_true] at h
  rw [← optimal_witness_iff P s.1]
  exact ⟨fun eq => ⟨h.1,eq⟩,fun ok => ok.2⟩

theorem solution_spec :
    let s := solution P
    let w := treewidth (HasseAdj P.code.rel)
    (∃ v ∈ minJumpExts (R := P.code.rel) univ,
      s.1.2 = v.map Fin.val ∧ s.1.1 = jumps (R := P.code.rel) v) ∧
    s.2.1 ≤ w ∧ w ≤ s.2.2.1 ∧ s.2.2.1 ≤ 5*(s.2.1+1) ∧
    s.2.2.2.length ≤ 2*P.code.N+1 ∧ BagTree.width s.2.2.2 = s.2.2.1 ∧
    ∃ T : BagTree (Fin P.code.N), BagTree.readFin P.code.N s.2.2.2 = some T ∧
      BagTree.Valid (HasseAdj P.code.rel) T s.2.2.1 := by
  obtain ⟨lo,hi,bd,len,T,hT,tape,_⟩ := decompose_spec P
  exact ⟨(solutionBit_optimal P (solution_checked P)).mp rfl,lo,hi,bd,len,rfl,
    T,(BagTree.readFin_iff _ T).mpr tape,hT⟩

theorem witnessBit_size {q : ℕ × List ℕ} (h : witnessBit P q = true) :
    let n := P.code.N
    csize q ≤ n*n+2*n+3 := by
  obtain ⟨v,hv,list,value⟩ := (witnessBit_iff P q).mp h
  have len : v.length = P.code.N := by
    rw [length_isExt' (mem_exts.mp hv),card_univ,Fintype.card_fin]
  have count : q.1 ≤ P.code.N := by rw [value,jumps,len]; omega
  have size : csize q.2 ≤ listBudget P.code.N P.code.N := by
    rw [list]
    apply listBudget_bound (xs := v.map Fin.val) (n := P.code.N) (d := P.code.N)
      (by rw [List.length_map]; exact len.le)
    intro i hi
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    exact x.isLt
  unfold listBudget at size
  change q.1+1+csize q.2+1 ≤ P.code.N*P.code.N+2*P.code.N+3
  omega

theorem reportBit_size {a : BagReport} (h : reportBit P a = true) :
    let n := P.code.N
    csize a ≤ (2*n+1)*(n*n+n+4) + 4*n + 6 := by
  obtain ⟨⟨measured,T,tape,valid⟩,⟨lo,_,len⟩,_⟩ := (reportBit_iff P a).mp h
  rw [tape] at measured len
  have bound : a.2.1 ≤ P.code.N := by
    rw [← measured,BagTree.width_le]
    exact fun p => (valid.row_bound p).trans (Nat.le_succ _)
  have cost := valid.tape_bound len
  rw [← tape] at cost
  change a.1+1+(a.2.1+1+csize a.2.2+1)+1 ≤
    (2*P.code.N+1)*(P.code.N*P.code.N+P.code.N+4) + 4*P.code.N + 6
  omega

theorem solutionBit_size {s : Solution} (h : solutionBit P s = true) :
    let n := P.code.N
    csize s ≤ (2*n+1)*(n*n+n+4) + n*n + 6*n + 10 := by
  rw [solutionBit,Bool.and_eq_true] at h
  have left := witnessBit_size P h.1
  have right := reportBit_size P h.2
  change csize s.1 + csize s.2 + 1 ≤
    (2*P.code.N+1)*(P.code.N*P.code.N+P.code.N+4) + P.code.N*P.code.N + 6*P.code.N + 10
  omega

end HasseJump.Frontier.Transfer.Traversal
