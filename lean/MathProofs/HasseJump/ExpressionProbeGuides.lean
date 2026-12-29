import MathProofs.HasseJump.ExpressionProbeMachine

/-! # Add optional supports to the intervals of the computed permutation

Even if the extra list alone admits no presentation, the combined
search has a bounded successful trial. Different forks may use
supports supplied by different lists.
-/

namespace HasseJump.Clique.Search.Probe.Table
open HasseTreedepth Param Slots.Syntax Exterior
open Profiles (target width)
open Cuts.Numeric (Masks)

def primary (p : Poset) := intervals p.code.N (permutation p)

def together (D : Poset → Masks) (p : Poset) := primary p ++ D p

def build (d : Bool) (D : Poset → Masks) (p : Poset) :=
  Exterior.solve d (request (together D) p)

theorem primary_admits (d : Bool) (p : Poset) :
    AdmitsOn d p (primary p) (Probe.budget d (width false p)) := by
  obtain ⟨ask,ok,impl⟩ := implements
  rw [primary,permutation,Numeric.final_eq ok impl]
  refine (supports ok p d).admits ?_ le_rfl
  have pos : 0 < limit (width false p) := Nat.pow_pos (by decide)
  cases d <;> simp only [Probe.budget,Bool.cond_true,Bool.cond_false] <;> omega

variable {M : CostModel} {d : Bool} {D : Poset → Masks} {p : Poset} {k : ℕ}

theorem combine_guide (h : AdmitsOn d p (primary p) k ∨ AdmitsOn d p (D p) k) :
    AdmitsOn d p (together D p) k := by
  rcases h with ⟨t,g,pres⟩ | ⟨t,g,pres⟩
  · exact ⟨t,g.mono (fun _ a => List.mem_append_left (D p) a),pres⟩
  · exact ⟨t,g.mono (fun _ a => List.mem_append_right (primary p) a),pres⟩

theorem build_time (gen : Fast M d (fun _ => True) D) :
    Fast M d (fun _ => True) (build d D) := by
  have xs : Fast M d (fun _ => True) primary := ((common M).1 d).intervals
  have all : Fast M d (fun _ => True) (together D) :=
    (xs.pair gen).post (z := fun z : Masks × Masks => z.1 ++ z.2) (PTS.append' PTS.fst PTS.snd)
  refine all.synthesize (g := Probe.budget d) ?_
  exact fun q _ => (combine_guide (D := D) (.inl (primary_admits d q))).mono (budget_le d q)

theorem build_spec (d : Bool) (D : Poset → Masks) (p : Poset) :
    let w := build d D p
    width d p ≤ w.1 ∧ w.1 ≤ Probe.budget d (width false p) ∧
    (∀ j, AdmitsOn d p (together D p) j ↔ w.1 ≤ j) ∧
    ∃ t : Term (Fin p.code.N) (Fin w.1), t.Presents d (target d p) ∧
      Guided (Listed (together D p)) t ∧ w = source t ∧
      ∀ u : Term (Fin p.code.N) (Fin w.1), Guided (Listed (together D p)) u →
        u.Presents d (target d p) → t.nodes ≤ u.nodes := by
  have h := combine_guide (D := D) (.inl (primary_admits d p))
  obtain ⟨lo,hi,exactly,t,v,g,e,_,best⟩ := Exterior.spec (q := request (together D) p) h
  exact ⟨lo,hi,exactly,t,v,g,e,best⟩

theorem build_le (h : AdmitsOn d p (D p) k) : (build d D p).1 ≤ k :=
  ((build_spec d D p).2.2.1 k).mp (combine_guide (D := D) (.inr h))

end HasseJump.Clique.Search.Probe.Table
