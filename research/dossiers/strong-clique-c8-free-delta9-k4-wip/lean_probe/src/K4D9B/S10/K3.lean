module

public import K4D9B.S10.Kn
import K4D9B.S10.M3

/-! K4D9B.S10.K3 — the SC-cut reps [92, 93, 94, 95, 96, 98, 99, 100, 103, 104, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] of cut10 (chunk 3; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.S10.K
open SimpleGraph KGen K4D10F K4D10S.CS K4D10M K4D9B K4D9B.L

variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

set_option maxRecDepth 8000 in
theorem ok3 {G H : SimpleGraph V} (hsc : SC G H) (hfree : ¬ cycleGraph 8 ⊑ G) {Q : Finset V} {e : ℕ → V} :
    ∀ k ∈ ([92, 93, 94, 95, 96, 98, 99, 100, 103, 104, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] : List Nat), ¬ Lab 10 H Q e (bank10.getD k 0) := by
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M3.s92) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M3.s93) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M3.s94) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M3.s95) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M3.s96) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M3.s98) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M3.s99) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M3.s100) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M3.s103) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M3.s104) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M3.s105) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M3.s106) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M3.s109) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M3.s110) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M3.s111) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M3.s112) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M3.s113) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M3.s114) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M3.s115) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M3.s116) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M3.s117) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M3.s118) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M3.s119) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M3.s120) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M3.s121) (hM := by decide), ?_⟩
  intro _ h
  cases h

end K4D9B.S10.K
end
