import MathProofs.PolyspacePoset.FactorCompare

/-! The cost of printing a bit string also pays for its length.
This lets a caller bound a pass over a generated binary argument
without a second size analysis for its encoding. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

theorem Runs.printed {p : Prog} {s r : File} {t : ℕ} (h : Runs p s r t) :
    r.out.length ≤ s.out.length + t := by
  induction h with
  | @atom s r =>
    simp only [Rule.act,Change.act,List.length_append]
    cases (r.select (r.pin.sense s)).put <;> simp [Nat.add_comm]
  | seq | yes | no | exitLoop | again | more => omega

variable {X : Type} {W : Scope X}

theorem Marked.small {u : X → Strip} (m : Marked W u) : Small W (fun x => (u x).length) := by
  obtain ⟨a,pa,p,h⟩ := m W.depth le_rfl
  refine ⟨a,pa,?_⟩
  intro x
  let s := fun i => if i < W.depth then (W.value x i).getD 0 else 0
  have k : Fits W x W.depth s := by
    constructor
    · intro i hi v hv
      simp [s,hi,hv]
    · intro i hi
      exact ite_eq_right hi.not_gt
  simpa only [layout,List.append_nil,List.length_nil,List.length_map,Nat.zero_add] using (h x s [] k).printed

theorem Makes.printCopies {k : X → ℕ} (h : Makes W k) (u : Strip) :
    Marked W (fun x => (List.replicate (k x) u).flatten) := by
  apply (h.loop (fun _ _ => u.map Mark.bit) (fun _ _ => PrintsAt.fixed _ _)).eq
  intro x
  dsimp only
  induction k x with
  | zero => rfl
  | succ i ih => rw [pieces_succ,List.replicate_succ,List.flatten_cons,List.map_append,ih]

end PolyspacePoset.Store.Physical.Builder
