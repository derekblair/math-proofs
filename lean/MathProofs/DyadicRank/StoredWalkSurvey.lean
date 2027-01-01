import MathProofs.DyadicRank.StoredWalkSlices

/-! A single scan of the target array counts every two-edge walk,
including a return, by reading the two boundaries of its middle row. -/
namespace DyadicRank.StoredWalk.Stamp
variable {n : Nat}

def tally (s : State n) (p : Nat × Nat) (z : Fin n) :=
  (p.1 + degree s z, p.2 + 3)

def measure (s : State n) := s.data.foldl (tally s) (0,0)

theorem tally_spec (s : State n) (zs : List (Fin n)) (p : Nat × Nat) :
    zs.foldl (tally s) p = (p.1 + totalOn zs (degree s), p.2 + 3 * zs.length) := by
  induction zs generalizing p with
  | nil => simp [totalOn]
  | cons z zs ih =>
    simp only [List.foldl_cons, ih, tally, totalOn, List.map_cons, List.sum_cons, List.length_cons]
    exact Prod.ext (Nat.add_assoc ..) (by dsimp; omega)

theorem flat_degree (N : Graph n) (xs : List (Fin n)) :
    totalOn (xs.flatMap (fun z => (row N z).reverse)) (degree (compact N)) =
      totalOn xs (fun x => (scan N x).length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold totalOn at ih ⊢
    rw [List.flatMap_cons, List.map_append, List.sum_append_nat, ih, List.map_reverse,
      List.sum_reverse_nat, List.map_cons, List.sum_cons, scan_size]
    rw [show degree (compact N) = fun z => (row N z).length from funext (degree_eq N)]

theorem measure_eq (N : Graph n) :
    measure (compact N) = (walks N, 3 * arcs N) := by
  rw [measure, ← Array.foldl_toList, tally_spec, Array.length_toList, (fits N).1,
    (compact_spec N).1, flat_degree]
  simp [walks]

theorem unique_id {α : Type} [DecidableEq α] {xs : List α} (h : xs.Nodup) : unique xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp h
    rw [unique, ite_eq_right hx, ih ht]

theorem row_recover (N : Graph n) : row (recover (compact N)) = row N := by
  rw [recover_eq]
  funext x
  exact unique_id (unique_nodup _)

theorem walks_recover (N : Graph n) : walks (recover (compact N)) = walks N := by
  simp only [walks, scan, row_recover]

theorem build_recover {p : Nat} (N : Graph n) (bs : List (Blocks p)) :
    build (recover (compact N)) bs = build N bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have he : branch (recover (compact N)) b = branch N b := by
      have hj : jobs (recover (compact N)) = jobs N := by
        funext x
        simp only [jobs, group, hits, scan, row_recover]
      rw [branch, branch, work, work, hj]
    rw [build, ih, he, build]

end DyadicRank.StoredWalk.Stamp
