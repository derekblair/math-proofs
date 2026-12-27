import MathProofs.HasseJump.CountTargetSpec

/-! # Root flags before instruction emission

The exact offsets follow from the order of the paired writes. They do
not depend on the lengths of the individual sums or on the prefix.
-/

namespace HasseJump.CountProgram
open Sheets
open Binary (Rows value)
open HasseTreedepth Param

namespace Guarded

private theorem pair_length (p : Program) (l : RowLine) :
    (storePair p l).length = p.length+2 := by
  simp [storePair]

theorem emit_address {α : Type} [DecidableEq α] (p : Program) (f : α → RowLine)
    (xs : List α) (nd : xs.Nodup) (j : ℕ) (hj : j < xs.length) :
    (emit p f xs).1.length+1-((emit p f xs).2 xs[j]).1 = 2*j+1 := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [emit,List.getElem_cons_zero,ite_eq_left (rfl : x = x),pair_length]
      omega
    | succ j =>
      have lt : j < xs.length := Nat.lt_of_succ_lt_succ hj
      have ne : xs[j] ≠ x := fun e => fresh (e ▸ List.getElem_mem lt)
      have prev := ih tail j lt
      simp only [emit,List.getElem_cons_succ,ite_eq_right ne,pair_length]
      omega

theorem build_address {V : Type} [DecidableEq V] [Fintype V] (keys : List (V × V))
    (v : Weight V) (s : Frontier.Schedule V) (E : Arcs V) (p : Program) (j : ℕ)
    (hj : j < (Builder.layout v s E).length) :
    let b := build keys v s E p
    b.1.length+1-(b.2 (Builder.layout v s E)[j]).1 = 2*j+1 := by
  have nd : (Builder.layout v s E).Nodup := targetList_nodup _
  cases s <;> rw [build,buildRows] <;> exact emit_address _ _ _ nd j hj

end Guarded

namespace Targets

private theorem flags_eq (t : Rows) (xs : List Row) (z : ℕ) (addr : Row → ℕ)
    (rows : unpackRows t = xs) (best : value (Binary.best (t.map Prod.snd)) = z)
    (atRow : ∀ j (hj : j < xs.length), addr xs[j] = 2*j+1) :
    flags t = xs.map (fun r => (addr r,decide (r.2 = (z : ℤ)))) := by
  subst xs
  apply List.ext_getElem
  · simp only [flags,unpackRows,List.length_map,List.length_range]
  intro j hj _
  have lt : j < t.length := by simpa only [flags,List.length_map,List.length_range] using hj
  have pos := atRow j (by simpa only [unpackRows,List.length_map] using lt)
  simp only [unpackRows,List.getElem_map] at pos
  simp only [flags,unpackRows,List.getElem_map,List.getElem_range,pos]
  rw [getD_of_lt [] (by simpa only [List.length_map] using lt),List.getElem_map]
  refine Prod.ext rfl (Bool.eq_iff_iff.mpr ?_)
  simp [numericEq_iff,best]

/-- Both root fields are generated directly from the numerical traversal. -/
theorem generate_root (P : Poset) (w : Weights) :
    let v := signed P.code.N w
    (generate P w).1 = (Guarded.prepare P v).2.1 ∧
      (generate P w).2.1 = (Guarded.prepare P v).2.2.2 := by
  let v := signed P.code.N w
  let E := coversB P.code.rel
  let b := Guarded.build (Binary.pairs P.code.N) v (selected P) E []
  obtain ⟨rows,best⟩ := root_spec w P
  refine ⟨permissions_eq P,?_⟩
  exact flags_eq (rootRows (generate P w).2.2) (Builder.layout v (selected P) E)
    (baseline P v) (fun r => b.1.length+1-(b.2 r).1) rows best
    (Guarded.build_address (Binary.pairs P.code.N) v (selected P) E [])

def complete (n : ℕ) (c : Catalog) (p : Guarded.Program) : Guarded.Template :=
  (n,c.1,p,c.2.1)

theorem complete_eq (P : Poset) (w : Weights) :
    let t := Guarded.prepare P (signed P.code.N w)
    complete P.code.N (generate P w) t.2.2.1 = t := by
  obtain ⟨mask,top⟩ := generate_root P w
  exact Prod.ext rfl (Prod.ext mask (Prod.ext rfl top))

end Targets
end HasseJump.CountProgram
