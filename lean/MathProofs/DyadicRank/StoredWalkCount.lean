import MathProofs.DyadicRank.StoredWalkFormula

/-! Exact gate count for each partition. Every middle list is traversed
once per block and each selected middle weight costs one product. -/
namespace DyadicRank.StoredWalk
variable {p n : Nat}

def digits (bs : Blocks p) := totalOn bs List.length

theorem mono_count (b : Block p) (z : Fin n) : gates (mono z b) = b.length := by
  induction b with
  | nil => rfl
  | cons i b ih =>
    unfold mono at ih ⊢
    simp only [chain, gates, ih, Nat.zero_add, List.length_cons]

theorem choice_count (b : Block p) (zs : List (Fin n)) :
    gates (choices zs b) = (b.length + 1) * zs.length := by
  induction zs with
  | nil => simp [choices, chain, gates]
  | cons z zs ih =>
    unfold choices at ih ⊢
    rw [chain, gates, mono_count, ih, List.length_cons, Nat.mul_succ]
    omega

theorem term_count (bs : Blocks p) (a : Pair n) :
    gates (term bs a) = (digits bs + bs.length) * a.2.2.length + bs.length + 1 := by
  induction bs with
  | nil => simp [term, ends, chain, gates, digits, totalOn]
  | cons b bs ih =>
    unfold term at ih ⊢
    rw [chain, gates, choice_count, ih]
    simp only [digits, totalOn, List.map_cons, List.sum_cons, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    omega

theorem row_count (bs : Blocks p) (N : Graph n) (x : Fin n) (e : Expr) :
    gates (chain false (term bs) e (jobs N x)) =
      (digits bs + bs.length) * (hits N x).length +
        (bs.length + 2) * (group N x).keys.length + gates e := by
  rw [← volume_bins (hits N x)]
  change gates (chain false (term bs) e
    ((group N x).keys.map fun y => (x, y, (group N x).mids y))) =
    _ * volume (group N x).mids (group N x).keys + _ + _
  generalize (group N x).keys = ks
  induction ks with
  | nil => simp [chain, volume]
  | cons y ks ih =>
    rw [List.map_cons, chain, gates, term_count, ih]
    simp only [volume, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

theorem chain_append {α : Type} (c : Bool) (f : α → Expr) (e : Expr) (xs ys : List α) :
    chain c f e (xs ++ ys) = chain c f (chain c f e ys) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, chain, ih, chain]

theorem branch_count (N : Graph n) (bs : Blocks p) :
    gates (branch N bs) =
      (digits bs + bs.length) * useful N + (bs.length + 2) * active N := by
  unfold branch work useful active totalOn
  generalize List.finRange n = xs
  induction xs with
  | nil => simp [chain, gates]
  | cons x xs ih =>
    rw [List.flatMap_cons, chain_append, row_count, ih]
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

theorem branch_bound (N : Graph n) (bs : Blocks p) (hd : digits bs = p)
    (hb : bs.length ≤ p) : gates (branch N bs) ≤ (3*p+2) * walks N := by
  obtain ⟨ha, hu⟩ := survey N
  rw [branch_count, hd]
  exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ hu)
    (Nat.mul_le_mul_left _ (Nat.le_trans ha hu)))
      (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega))

end DyadicRank.StoredWalk
