module

public import K4D9U3.World
public import K4D9U3.WFB

/-!
K4D9U3.WF — static well-formedness of the concrete certificate parameters (erratum L-M1 of REVIEW_K4D9_LEAN.md;
K4D9U3 copy by nu3/mknu.py; native, Neon review pending). `wfB q cq F` checks every cq pair is < q and not a loop, and that `dF F v` equals the
number of F-neighbours of v, so the `cqlt`/`Fdeg` fields of `Hyp` and the looplessness implied by `cQ` are
satisfiable; each audited vector is checked by `decide`, so its `¬ Hyp` theorem is not vacuous on these fields.
-/

@[expose] public section
namespace K4D9U3
open K4D9C3

theorem wf_static {q : Nat} {cq F : List (Nat × Nat)} (h : wfB q cq F = true) :
    (∀ p ∈ cq, p.1 < q ∧ p.2 < q ∧ p.1 ≠ p.2) ∧
    (∀ v < 3, dF F v = ((List.range 3).filter fun w => w != v && isF F v w).length) := by
  simp only [wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq,
    List.mem_range] at h
  exact ⟨fun p hp => ⟨(h.1 p hp).1.1, (h.1 p hp).1.2, (h.1 p hp).2⟩, fun v hv => h.2 v hv⟩


end K4D9U3
end
