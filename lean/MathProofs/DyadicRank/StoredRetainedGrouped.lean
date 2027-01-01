import MathProofs.DyadicRank.StoredRetainedPairs
import MathProofs.DyadicRank.StoredBodyGraph

/-! Compare one retained contraction with the walk expression on all
directions. At a marked load its two coordinates give the grouped
mass and the grouped weighted pin in the field of the archive. -/
noncomputable section
namespace DyadicRank.StoredRetained
open StoredBit StoredBody StoredPad
variable {n p q : ℕ} {N : Pattern.Host n} {b : Fin n}
  {o : Order (Fin (n+n))} {a : Hier.Store (Fin (n+n)) (ZMod q) (depth o)}
  {u : List ℕ}

theorem copy_zero (b : Fin n) (u : List ℕ) (v d : StoredLift.Weight q)
    {i : ℕ} (hi : i < p+2) (ha : i < opened u+2) (y : Fin n) :
    portRow (loadRow p b u v d) i (extra y) = 0 := by
  have hy : n+y.val < 2*n := by omega
  obtain ⟨hr,hc⟩ := split_index i hy
  change dual (loadRow p b u v d (loc n i (n+y.val))) = 0
  rw [load_at b u v d hi hy]
  simp only [StoredLift.assign,StoredLift.factors,hr,hc,ha,ite_true,
    ite_eq_right (show ¬ n+y.val < n by omega),StoredLift.changeBy]
  rfl

theorem load_formula (R : ℕ) (v d : StoredLift.Weight q)
    (ha : Hier.Holds (Sparse.edge (ZMod q) (hostList N b)) (depth o) o.vertices a)
    (hp : 0 < p) (hu : u.length = p) :
    contraction p R o a (loadRow p b u v d) =
      dual (StoredWalk.eval combineJet (loadRow p b u v d) (formula p N b)) := by
  have hn : u ≠ [] := by intro h; simp [h] at hu; omega
  obtain ⟨_,hi⟩ := List.exists_mem_of_ne_nil _ hn
  have ho := Mix.below_opened hi
  rw [contraction_eq _ p R ha]
  exact dense_formula _ N b hp (copy_zero b u v d (by omega) (by omega) b)
    (copy_zero b u v d (by omega) (by omega)) (copy_zero b u v d (by omega) (by omega))

theorem contraction_formula (R : ℕ) (z : Pattern.Weight p n) (j : Pattern.Role p × Fin n)
    (ha : Hier.Holds (Sparse.edge (ZMod q) (hostList N b)) (depth o) o.vertices a)
    (hp : 0 < p) (hu : u ∈ partitions p) :
    contraction p R o a (markedLoad q z j b u) =
      dual (StoredWalk.eval combineJet (markedLoad q z j b u) (formula p N b)) :=
  load_formula R _ _ ha hp ((mem_partitions _ _).mp hu).1

theorem grouped (R : ℕ) (z : Pattern.Weight p n) (j : Pattern.Role p × Fin n)
    (ha : Hier.Holds (Sparse.edge (ZMod q) (hostList N b)) (depth o) o.vertices a)
    (hp : 0 < p) (hu : u ∈ partitions p) :
    let c := contraction p R o a (markedLoad q z j b u)
    c.fst = ((Raw.mass (Pattern.grouped (Pattern.loose p N) u) z : ℤ) : ZMod q) ∧
    c.snd = ((Raw.mass (Pattern.grouped (Pattern.atSite N j) u) z : ℤ) : ZMod q) := by
  have hl := ((mem_partitions _ _).mp hu).1
  dsimp only
  rw [contraction_formula R z j ha hp hu,formula_eval q z j b hu N,
    ← scalar_mass hp N u hl z j,← marked_mass hp N u hl z j]
  exact ⟨rfl,rfl⟩

end DyadicRank.StoredRetained
