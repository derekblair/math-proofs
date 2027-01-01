import MathProofs.DyadicRank.StoredBodyFormula
import MathProofs.DyadicRank.StoredWalkCount

/-! There is one sum per middle row and one final product per active
pair. The number of partition words never enters the program size. -/
namespace DyadicRank.StoredBody
open StoredWalk
variable {n p : Nat}

theorem factor_count (a : Fin n) (zs : List (Fin n)) (i : Fin p) :
    gates (factor a zs i) = zs.length := by
  unfold factor
  induction zs with
  | nil => rfl
  | cons z zs ih => rw [chain, gates, gates, ih, Nat.zero_add, List.length_cons]

theorem piece_count (p : Nat) (a : Fin n) (t : Pair n) :
    gates (piece p a t) = p*t.2.2.length + p + 1 := by
  have aux (is : List (Fin p)) :
      gates (chain true (factor a t.2.2) (endpoints t) is) =
        is.length*t.2.2.length + is.length + 1 := by
    induction is with
    | nil => simp [chain, endpoints, gates]
    | cons i is ih =>
      rw [chain, gates, factor_count, ih, List.length_cons, Nat.succ_mul]
      omega
  simpa only [piece, List.length_finRange] using aux (List.finRange p)

theorem jobs_count (p : Nat) (N : Graph n) (a x : Fin n) (e : Expr) :
    gates (chain false (piece p a) e (jobs N x)) =
      p*(hits N x).length + (p+2)*(group N x).keys.length + gates e := by
  rw [← volume_bins (hits N x)]
  change gates (chain false (piece p a) e
    ((group N x).keys.map fun y => (x, y, (group N x).mids y))) =
      p * volume (group N x).mids (group N x).keys + _ + _
  generalize (group N x).keys = ks
  induction ks with
  | nil => simp [chain, volume]
  | cons y ks ih =>
    rw [List.map_cons, chain, gates, piece_count, ih]
    simp only [volume, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

def size (p : Nat) (N : Graph n) := p*useful N + (p+2)*active N
def cells (p : Nat) (N : Graph n) := first p n + 6*size p N

theorem formula_count (p : Nat) (N : Graph n) (a : Fin n) :
    gates (formula p N a) = size p N := by
  unfold formula work size useful active totalOn
  generalize List.finRange n = xs
  induction xs with
  | nil => simp [chain, gates]
  | cons x xs ih =>
    rw [List.flatMap_cons, chain_append, jobs_count, ih]
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

theorem generate_count (p : Nat) (N : Graph n) (a : Fin n) :
    (generate p N a).1.length = size p N := by
  simp only [generate, emit_count, formula_count, List.length_nil, Nat.zero_add]

theorem size_le (p : Nat) (N : Graph n) : size p N ≤ (2*p+2)*walks N := by
  obtain ⟨ha, hu⟩ := survey N
  exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left p hu)
    (Nat.mul_le_mul_left (p+2) (Nat.le_trans ha hu)))
    (by rw [← Nat.add_mul, show p+(p+2) = 2*p+2 by omega]; exact Nat.le_refl _)

end DyadicRank.StoredBody
