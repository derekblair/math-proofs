module

public import K4D9B.S10.Kn
import K4D9B.S10.M1

/-! K4D9B.S10.K1 — the SC-cut reps [30, 32, 34, 35, 36, 38, 39, 40, 41, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 60, 61] of cut10 (chunk 1; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.S10.K
open SimpleGraph KGen K4D10F K4D10S.CS K4D10M K4D9B K4D9B.L

variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

set_option maxRecDepth 8000 in
theorem ok1 {G H : SimpleGraph V} (hsc : SC G H) (hfree : ¬ cycleGraph 8 ⊑ G) {Q : Finset V} {e : ℕ → V} :
    ∀ k ∈ ([30, 32, 34, 35, 36, 38, 39, 40, 41, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 60, 61] : List Nat), ¬ Lab 10 H Q e (bank10.getD k 0) := by
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M1.s30) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M1.s32) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M1.s34) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M1.s35) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M1.s36) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M1.s38) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M1.s39) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M1.s40) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M1.s41) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M1.s43) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M1.s44) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M1.s46) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M1.s47) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M1.s48) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M1.s49) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M1.s50) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M1.s51) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M1.s52) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M1.s53) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M1.s55) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M1.s56) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M1.s57) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M1.s58) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M1.s60) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M1.s61) (hM := by decide), ?_⟩
  intro _ h
  cases h

end K4D9B.S10.K
end
