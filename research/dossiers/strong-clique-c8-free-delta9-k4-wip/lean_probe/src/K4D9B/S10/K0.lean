module

public import K4D9B.S10.Kn
import K4D9B.S10.M0

/-! K4D9B.S10.K0 — the SC-cut reps [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29] of cut10 (chunk 0; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.S10.K
open SimpleGraph KGen K4D10F K4D10S.CS K4D10M K4D9B K4D9B.L

variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

set_option maxRecDepth 8000 in
theorem ok0 {G H : SimpleGraph V} (hsc : SC G H) (hfree : ¬ cycleGraph 8 ⊑ G) {Q : Finset V} {e : ℕ → V} :
    ∀ k ∈ ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29] : List Nat), ¬ Lab 10 H Q e (bank10.getD k 0) := by
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M0.s0) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M0.s1) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M0.s2) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M0.s3) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M0.s5) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M0.s6) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M0.s7) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M0.s8) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M0.s9) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M0.s10) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M0.s12) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M0.s13) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M0.s14) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M0.s15) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M0.s17) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M0.s18) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M0.s19) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M0.s20) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M0.s21) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M0.s22) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M0.s23) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M0.s24) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M0.s26) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M0.s27) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M0.s29) (hM := by decide), ?_⟩
  intro _ h
  cases h

end K4D9B.S10.K
end
