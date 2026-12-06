module

public import K4D9B.S10.Kn
public import K4D9B.Step10.C
import K4D9B.S10.K0
import K4D9B.S10.K1
import K4D9B.S10.K2
import K4D9B.S10.K3
import K4D9B.S10.K4
import K4D9B.S10.K5
import K4D9B.S10.K6

/-!
K4D9B.S10.K — the 166 SC-cut bank10 reps `cut10` admit no labelled copy in a C8-free SC graph (native, Neon review pending).
Chunks K0..K6 (one per S10.M module, `List.forall_mem_cons` chains), glued along `cut10 = l0 ++ … ++ l6`.
-/

@[expose] public section
namespace K4D9B.S10.K
open SimpleGraph KGen K4D10F K4D10S.CS K4D10M K4D9B K4D9B.L

variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

set_option maxRecDepth 8000 in
theorem cut10_split : K4D9B.St.cut10 = [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29] ++ ([30, 32, 34, 35, 36, 38, 39, 40, 41, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 60, 61] ++ ([62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 85, 86, 87, 88, 90, 91] ++ ([92, 93, 94, 95, 96, 98, 99, 100, 103, 104, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121] ++ ([122, 123, 124, 126, 129, 131, 132, 133, 135, 136, 139, 140, 141, 143, 144, 146, 147, 148, 149, 150, 151, 152, 154, 155, 157] ++ ([158, 159, 160, 163, 166, 168, 169, 170, 174, 210, 211, 212, 213, 214, 218, 219, 220, 221, 223, 224, 227, 228, 229, 231, 232] ++ ([233, 235, 237, 238, 240, 241, 242, 243, 245, 251, 252, 253, 255, 256, 257, 262])))))) := rfl

theorem cut10_ok {G H : SimpleGraph V} (hsc : SC G H) (hfree : ¬ cycleGraph 8 ⊑ G) {Q : Finset V} {e : ℕ → V} :
    ∀ k ∈ K4D9B.St.cut10, ¬ Lab 10 H Q e (bank10.getD k 0) := by
  rw [cut10_split]
  exact List.forall_mem_append.2 ⟨ok0 hsc hfree, List.forall_mem_append.2 ⟨ok1 hsc hfree, List.forall_mem_append.2 ⟨ok2 hsc hfree, List.forall_mem_append.2 ⟨ok3 hsc hfree, List.forall_mem_append.2 ⟨ok4 hsc hfree, List.forall_mem_append.2 ⟨ok5 hsc hfree, ok6 hsc hfree⟩⟩⟩⟩⟩⟩

end K4D9B.S10.K
end
