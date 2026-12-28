import MathProofs.HasseJump.BagExact
import MathProofs.HasseJump.BagInspectCost

/-! # A polynomial check of short witnesses to a treewidth upper bound

There is no width or size promise on the received tape. All passing
tapes have a uniform size bound independent of the allowance.
-/

namespace HasseJump.Frontier.BagTree
open HasseTreedepth Param

variable (P : Poset)

def shortBit (k : ℕ) (w : Tape) : Bool :=
  decide (w.length = 2*P.code.N+1) && within P k w

theorem pts_shortBit {M : CostModel} : PTS M fun x : Poset × ℕ × Tape =>
    shortBit x.1 x.2.1 x.2.2 := by
  have n : PTS M fun x : Poset × ℕ × Tape => x.1.code.N :=
    (PTS.fst.comp pts_posetCode).comp pts_N
  exact (PTS.eq' (PTS.length' PTS.snd.snd')
    (((PTS.const 2).mul n).add (PTS.const 1))).and' pts_within

theorem shortBit_size {k : ℕ} {w : Tape} (h : shortBit P k w = true) :
    let n := P.code.N
    csize w ≤ (2*n+1)*(n*n+n+4) + (2*n+1) + 1 := by
  rw [shortBit,Bool.and_eq_true,decide_eq_true_eq,within_iff] at h
  obtain ⟨len,T,rfl,valid⟩ := h
  exact valid.tape_bound len.le

theorem shortBit_iff (k : ℕ) :
    (∃ w, shortBit P k w = true) ↔ TreewidthLE (HasseAdj P.code.rel) k := by
  simp only [shortBit,Bool.and_eq_true,decide_eq_true_eq,within_iff,Exact.short_iff]
  constructor
  · rintro ⟨w,len,T,rfl,h⟩
    exact ⟨T,h,len⟩
  · rintro ⟨T,h,len⟩
    exact ⟨_,len,T,rfl,h⟩

/-- At the least allowance every passing tape measures exactly that width. -/
theorem attained :
    let k := treewidth (HasseAdj P.code.rel)
    ∃ w : Tape, w.length = 2*P.code.N+1 ∧ inspectWidth P k w = true := by
  let k := treewidth (HasseAdj P.code.rel)
  obtain ⟨w,h⟩ := (shortBit_iff P k).mpr (treewidth_attained _)
  rw [shortBit,Bool.and_eq_true,decide_eq_true_eq,within,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨len,ok,le⟩ := h
  obtain ⟨T,_,valid⟩ := (inspect_iff P w).mp ok
  have lo : k ≤ width w :=
    Nat.sInf_le (s := {t | TreewidthLE (HasseAdj P.code.rel) t}) valid.treewidth
  refine ⟨w,len,?_⟩
  rw [inspectWidth,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨le_antisymm le lo,ok⟩

theorem treewidth_le_iff (k : ℕ) :
    treewidth (HasseAdj P.code.rel) ≤ k ↔ ∃ w, shortBit P k w = true := by
  constructor
  · intro h
    obtain ⟨w,len,check⟩ := attained P
    rw [inspectWidth,Bool.and_eq_true,decide_eq_true_eq] at check
    refine ⟨w,?_⟩
    rw [shortBit,Bool.and_eq_true,decide_eq_true_eq,within,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨len,check.2,check.1.le.trans h⟩
  · exact fun h => Nat.sInf_le (s := {t | TreewidthLE (HasseAdj P.code.rel) t})
      ((shortBit_iff P k).mp h)

end HasseJump.Frontier.BagTree
