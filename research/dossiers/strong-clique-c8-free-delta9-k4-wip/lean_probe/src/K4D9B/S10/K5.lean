module

public import K4D9B.S10.Kn
import K4D9B.S10.M5

/-! K4D9B.S10.K5 — the SC-cut reps [158, 159, 160, 163, 166, 168, 169, 170, 174, 210, 211, 212, 213, 214, 218, 219, 220, 221, 223, 224, 227, 228, 229, 231, 232] of cut10 (chunk 5; native, Neon review pending). -/

@[expose] public section
namespace K4D9B.S10.K
open SimpleGraph KGen K4D10F K4D10S.CS K4D10M K4D9B K4D9B.L

variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

set_option maxRecDepth 8000 in
theorem ok5 {G H : SimpleGraph V} (hsc : SC G H) (hfree : ¬ cycleGraph 8 ⊑ G) {Q : Finset V} {e : ℕ → V} :
    ∀ k ∈ ([158, 159, 160, 163, 166, 168, 169, 170, 174, 210, 211, 212, 213, 214, 218, 219, 220, 221, 223, 224, 227, 228, 229, 231, 232] : List Nat), ¬ Lab 10 H Q e (bank10.getD k 0) := by
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M5.s158) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M5.s159) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M5.s160) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M5.s163) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M5.s166) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M5.s168) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M5.s169) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M5.s170) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M5.s174) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M5.s210) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M5.s211) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M5.s212) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M5.s213) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M5.s214) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M5.s218) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M5.s219) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M5.s220) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M5.s221) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M5.s223) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M5.s224) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M5.s227) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M5.s228) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M5.s229) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M5.s231) (hM := by decide), ?_⟩
  refine List.forall_mem_cons.2 ⟨fun hL => nsc hsc hfree hL (h := K4D9B.S10.M5.s232) (hM := by decide), ?_⟩
  intro _ h
  cases h

end K4D9B.S10.K
end
