import MathProofs.HasseJump.AnnotationPanels

/-! # Reading back a legal annotation

The root flags and selected pairs determine the flags at every child.
The support test for matrix entries is essential in this direction.
-/

namespace HasseJump.Clique.Verifier
open Term

variable {V K X : Type} [DecidableEq V] [DecidableEq K] [Fintype V]

def answers (ks : List K) (t : Term V K) (S : V → V → Bool) : List Bool :=
  (questions ks t).map fun e => e S

theorem answers_fork (ks : List K) (l r : Term V K) (S : V → V → Bool) :
    answers ks (.fork l r) S = (answers ks l S ++ answers ks r S) ++
      (cells ks (panel l r S) ++ cells ks (panel r l S)) := by
  simp only [answers,questions,List.map_append,List.map_map,Function.comp_def,cells,panel]

variable {ks : List K} {t : Term V K} {w : List Bool} {f : X → V} {s : Script K X}
  {S C : V → V → Bool}

theorem Spells.read (parse : Spells ks t w X f s) (valid : t.Valid) (ok : Feasible C S)
    (legal : Script.Legal s) (inside : Inside S f (Script.graph s))
    (flags : Boundary S t f (Script.graph s)) :
    w = answers ks t S := by
  induction parse with
  | empty i => rfl
  | leaf v i a b =>
    have eq (d : Bool) :
        slot d (i,a,b) = flag (.leaf v i) v d S := by
      apply Bool.eq_iff_iff.mpr
      rw [flag,decide_eq_true_eq]
      exact flags d ()
    exact congrArg₂ List.cons (eq false) (congrArg (fun k => [k]) (eq true))
  | paint i j _ ih =>
    exact ih valid legal.1 ((unary_inside _ _ (recode i j) (fun _ _ => False) _).mp inside) flags
  | link i j _ ih =>
    exact ih valid.1 legal.1 ((unary_inside _ _ id (rect true i j) _).mp inside) flags
  | fork p q pl pr il ir =>
    have left := pl.named valid.1
    have right := pr.named valid.2.1
    rw [Script.graph] at inside
    have entries := (recorded_iff left right inside).mp legal.2.2.1
    have ds := (boundary_fork ok left right valid.2.2 inside).mp flags
    have es := (inside_fork _ _).mp inside
    rw [answers_fork,il valid.1 legal.1 es.1 ds.1,ir valid.2.1 legal.2.1 es.2.1 ds.2,
      entries.1,entries.2]

end HasseJump.Clique.Verifier
