module

public import K4D9P.World

/-!
K4D9P.WF — static well-formedness of the concrete certificate parameters (erratum L-M1 of REVIEW_K4D9_LEAN.md;
native, Neon review pending). `wfB q cq F` checks every cq pair is < q and not a loop, and that `dF F v` equals the
number of F-neighbours of v, so the `cqlt`/`Fdeg` fields of `Hyp` and the looplessness implied by `cQ` are
satisfiable; each audited vector is checked by `decide`, so its `¬ Hyp` theorem is not vacuous on these fields.
-/

@[expose] public section
namespace K4D9P
open K4D9C

def wfB (q : Nat) (cq F : List (Nat × Nat)) : Bool :=
  cq.all (fun p => decide (p.1 < q) && decide (p.2 < q) && p.1 != p.2) &&
    (List.range 4).all (fun v => dF F v == ((List.range 4).filter fun w => w != v && isF F v w).length)

theorem wf_static {q : Nat} {cq F : List (Nat × Nat)} (h : wfB q cq F = true) :
    (∀ p ∈ cq, p.1 < q ∧ p.2 < q ∧ p.1 ≠ p.2) ∧
    (∀ v < 4, dF F v = ((List.range 4).filter fun w => w != v && isF F v w).length) := by
  simp only [wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq,
    List.mem_range] at h
  exact ⟨fun p hp => ⟨(h.1 p hp).1.1, (h.1 p hp).1.2, (h.1 p hp).2⟩, fun v hv => h.2 v hv⟩

theorem wfX1 : wfB 7 [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (4, 5)] [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3)] = true := by decide
theorem wfX2 : wfB 8 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (5, 6), (5, 7), (6, 7)] [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] = true := by decide
theorem wfX3 : wfB 10 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (5, 6), (5, 7), (5, 8), (5, 9), (6, 7), (6, 8), (6, 9), (7, 8), (7, 9), (8, 9)] [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] = true := by decide
theorem wfK25 : wfB 7 [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6)] [(1, 2), (1, 3), (2, 3)] = true := by decide

end K4D9P
end
