module

public import K4D9U3.CertX

/-!
K4D9U3.CertW — single-clause `.fullD` leaves (native, Neon review pending). Core Lean only. New module on top of CertX
(CertX itself is unchanged, so no existing certificate module changes).
`wD` (CertX) is a disjunction of three families of clauses: (0) cap at some u, (1) for some u: nW u > 0 and DF u is empty or
every d ∈ DF u is too large for `free`, (2) for some u v: gate and no compatible pair (d, d') ∈ DF u × DF v.
The kernel evaluates `wD` left to right, i.e. all of family (1) (three DF lists) before reaching family (2). `wD1 c asg u` /
`wD2 c asg u v` are exactly the body of one clause of family (1) / (2), for a single index chosen by the emitter, so a leaf
only evaluates the clause that fires. Soundness is by reduction to `wD_sound`: a true clause makes the `List.any` true.
-/

@[expose] public section
namespace K4D9U3
open K4D9C3

/-- clause (1) of `wD` at a single index `u` (verbatim body of the second `List.any` in `wD`) -/
def wD1 (c : Ctx) (asg : List (Nat × Nat)) (u : Nat) : Bool :=
  let nW := fun u => c.m.getD u 0 - cntU c asg u
  let free := (List.range c.q).foldl (fun s b => s + (9 - popc 3 (lookup asg b) - getL c.degQ b)) 0
  decide (nW u > 0) && ((DF c asg u).isEmpty || (DF c asg u).all fun d => decide (nW u * popc c.q d > free))

/-- clause (2) of `wD` at a single pair `(u, v)` (verbatim body of the third `List.any` in `wD`) -/
def wD2 (c : Ctx) (asg : List (Nat × Nat)) (u v : Nat) : Bool :=
  let nW := fun u => c.m.getD u 0 - cntU c asg u
  gate (nW u) (nW v) u v && (DF c asg u).all fun d => (DF c asg v).all fun d' => !c.compat u d v d'

theorem wD_of_wD1 (c : Ctx) (asg : List (Nat × Nat)) (u : Nat) (hu : u < 3) (h : wD1 c asg u = true) :
    wD c asg = true := by
  unfold wD
  simp only [Bool.or_eq_true]
  exact Or.inl (Or.inr (List.any_eq_true.2 ⟨u, List.mem_range.2 hu, h⟩))

theorem wD_of_wD2 (c : Ctx) (asg : List (Nat × Nat)) (u v : Nat) (hu : u < 3) (hv : v < 3) (h : wD2 c asg u v = true) :
    wD c asg = true := by
  unfold wD
  simp only [Bool.or_eq_true]
  exact Or.inr (List.any_eq_true.2 ⟨u, List.mem_range.2 hu, List.any_eq_true.2 ⟨v, List.mem_range.2 hv, h⟩⟩)

/-- a `.fullD` leaf (rest = []) closed by one clause of family (1) -/
theorem recL_nil_wD1 (c : Ctx) (asg : List (Nat × Nat)) (u : Nat) (hu : u < 3) (h : wD1 c asg u = true) :
    c.recL [] asg = false := by
  unfold Ctx.recL; exact wD_sound c asg (wD_of_wD1 c asg u hu h)

/-- a `.fullD` leaf (rest = []) closed by one clause of family (2) -/
theorem recL_nil_wD2 (c : Ctx) (asg : List (Nat × Nat)) (u v : Nat) (hu : u < 3) (hv : v < 3)
    (h : wD2 c asg u v = true) : c.recL [] asg = false := by
  unfold Ctx.recL; exact wD_sound c asg (wD_of_wD2 c asg u v hu hv h)

end K4D9U3
end
