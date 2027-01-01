import MathProofs.DyadicRank.ScratchSurvey

/-! Observe each first-hop read during sizing. The second component
is used only in the charge. Neither loop nor allocation depends on it. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Scratch
open Arena (Word narrow)
open Neighbor (Index read vertices)
open Packed (headWidth)
open Route (Input)
variable {n p : ℕ}

abbrev Tally (n : ℕ) := Word (headWidth n) × ℕ

def countSpan (a : Index n) (y : Fin n) (s : Tally n) : Tally n :=
  (addSpan a y s.1,s.2+1)

theorem countSpan_fold (a : Index n) (ys : List (Fin n)) (s : Tally n) :
    ys.foldr (countSpan a) s = (ys.foldr (addSpan a) s.1,s.2+ys.length) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.foldr_cons,ih,countSpan,List.foldr_cons,List.length_cons,← Nat.add_assoc]

def countRow (a : Index n) (s : Tally n) (x : Fin n) : Tally n :=
  let z := read a x (countSpan a) (narrow _ 0,s.2)
  (higher s.1 z.1,z.2)

theorem countRow_spec (N : Input n) (hp : p ≠ 0) (s : Tally n) (x : Fin n) :
    countRow (padded N p) s x =
      (measure (padded N p) s.1 x,s.2+(neighbors N x).length) := by
  simp only [countRow,measure,volume,read_spec N hp,countSpan_fold]

private theorem count_fold (N : Input n) (hp : p ≠ 0) (xs : List (Fin n)) (s : Tally n) :
    xs.foldl (countRow (padded N p)) s = (xs.foldl (measure (padded N p)) s.1,
      s.2+(xs.map fun x => (neighbors N x).length).sum) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih,countRow_spec N hp,List.foldl_cons,List.map_cons,List.sum_cons]
    exact Prod.ext rfl (Nat.add_assoc _ _ _)

def counted (a : Index n) := vertices (countRow a) (narrow _ 0,0)

theorem counted_spec (N : Input n) (hp : p ≠ 0) :
    counted (padded N p) = (survey (padded N p),Linked.arcs N) := by
  simp only [counted,survey,Neighbor.vertices_spec,count_fold N hp,zero_add]
  rw [← List.sum_toFinset _ (List.nodup_finRange n),ids]
  exact Prod.ext rfl (Forward.arcs_eq N)

end DyadicRank.Sieve.Pinned.Discovery.Scratch
