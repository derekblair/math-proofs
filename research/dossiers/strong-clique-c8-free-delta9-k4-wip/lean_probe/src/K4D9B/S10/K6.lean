module

public import K4D9B.S10.Kn
import K4D9B.S10.M6

/-! K4D9B.S10.K6 — the SC-cut reps [233, 235, 237, 238, 240, 241, 242, 243, 245, 251, 252, 253, 255, 256, 257, 262] of cut10 (chunk 6; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.S10.K
open SimpleGraph KGen K4D10F K4D10S.CS K4D10M K4D9B K4D9B.L

variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

set_option maxRecDepth 8000 in
theorem ok6 {G H : SimpleGraph V} (hsc : SC G H) (hfree : ¬ cycleGraph 8 ⊑ G) {Q : Finset V} {e : ℕ → V} :
    ∀ k ∈ ([233, 235, 237, 238, 240, 241, 242, 243, 245, 251, 252, 253, 255, 256, 257, 262] : List Nat), ¬ Lab 10 H Q e (bank10.getD k 0) := by
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M6.s233) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M6.s235) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M6.s237) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M6.s238) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M6.s240) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M6.s241) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M6.s242) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M6.s243) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M6.s245) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M6.s251) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M6.s252) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M6.s253) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M6.s255) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M6.s256) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M6.s257) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M6.s262) (hM := by decide), ?_⟩
  intro _ h
  cases h

end K4D9B.S10.K
end
