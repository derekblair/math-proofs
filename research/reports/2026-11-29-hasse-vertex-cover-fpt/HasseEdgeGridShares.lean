import HasseEdgeSparseCosts

/-! Split the actual one-edge inspection clock into 64 four-batch
contributions. Each uses the same short-width sum on the common retained
interval. The point at one, up to three new endpoints, and all replicated
sign bits come from the visit columns. No complete table is required. -/
namespace HasseCounting.Stack.Minor.Sparse
open Residue
set_option maxHeartbeats 450000
set_option maxRecDepth 1000

private def column (b j : ℕ) := Residue.batch (Residue.metric j) b

private theorem negatives (k : ℕ) :
    Layout.gridVisits 2 (k+3) negative =
      ∑ b ∈ Finset.range 256, (column b 2 + (60555248+k) * column b 3) := by
  have stable (j : ℕ) : edgeVisits (20+j+1) negative = edgeVisits 21 negative := by
    refine visitsSum_tail edge_sweep_signs (by omega) negative ?_
    intro x y h
    have sign : y < 0 ↔ x < 0 := by
      rcases mul_pos_iff.mp h with ⟨a,b⟩ | ⟨a,b⟩ <;> omega
    simp only [negative, sign]
  have count : Layout.points 2 (k+3) = 20+(60555248+k) := by
    change k+3+1+60555264 = _
    omega
  change (∑ i ∈ Finset.range (Layout.points 2 (k+3)), edgeVisits (i+1) negative) = _
  have steady : (∑ j ∈ Finset.range (60555248+k), edgeVisits (20+j+1) negative) =
      ∑ _j ∈ Finset.range (60555248+k), edgeVisits 21 negative :=
    Finset.sum_congr rfl (fun j _ => stable j)
  rewrite [count, Finset.sum_range_add, steady,
    Finset.sum_const, Finset.card_range, smul_eq_mul, prefix_total (by decide : 20 ≤ 60555271),
    edge_total (by decide : 21 ≤ 60555271), Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

private theorem common :
    (∑ j ∈ Finset.range 60555267, edgeVisits (j+2) (inspection 320)) =
      Residue.total Dyadic.price := by
  have point (j : ℕ) (hj : j ∈ Finset.range 60555267) :=
    short_total (t := j+2) (by have := Finset.mem_range.mp hj; omega)
  rewrite [Finset.sum_congr rfl point]
  exact total_sum 60555267 (fun j x => fastInspection 320 (recover (j+2) x))

private theorem short (k : ℕ) (hk : k < 4) :
    Layout.gridVisits 2 (k+3) (inspection 320) =
      Residue.total Dyadic.price +
      ((∑ b ∈ Finset.range 256, column b 4) +
       ∑ b ∈ Finset.range 256, ∑ j ∈ Finset.range k, column b (5+j)) := by
  have count : Layout.points 2 (k+3) = 60555267+1+k := by
    change k+3+1+60555264 = _
    omega
  have last (j : ℕ) (hj : j ∈ Finset.range k) :
      edgeVisits (60555267+1+j+1) (inspection 320) =
        ∑ b ∈ Finset.range 256, column b (5+j) := by
    have lt := Finset.mem_range.mp hj
    rw [short_total (by omega : 60555267+1+j+1 ≤ 60555271),
      show (60555267:ℕ)+1+j+1 = 60555264+(5+j) by omega]
    have index (i : Fin 3) :
        Residue.metric (5+i.val) =
          fun x => fastInspection 320 (recover (60555264+(5+i.val)) x) := by
      fin_cases i <;> rfl
    have eq := index ⟨j, by omega⟩
    unfold column
    rewrite [eq]
    rfl
  change (∑ i ∈ Finset.range (Layout.points 2 (k+3)), edgeVisits (i+1) (inspection 320)) = _
  have one : edgeVisits 1 (inspection 320) =
      ∑ b ∈ Finset.range 256, column b 4 := by
    have eq : Residue.metric 4 = fun x => fastInspection 320 (recover 1 x) := rfl
    unfold column
    rewrite [eq]
    exact short_total (by decide)
  have parts (n m : ℕ) (f : ℕ → ℕ) (a b c : ℕ)
      (core : (∑ j ∈ Finset.range n, f (j+2)) = a) (head : f 1 = b)
      (tail : (∑ j ∈ Finset.range m, f (n+1+j+1)) = c) :
      (∑ j ∈ Finset.range (n+1+m), f (j+1)) = a + (b+c) := by
    rewrite [Finset.sum_range_add, Finset.sum_range_succ', core, head, tail]
    exact Nat.add_assoc _ _ _
  have extras : (∑ j ∈ Finset.range k, edgeVisits (60555267+1+j+1) (inspection 320)) =
      ∑ b ∈ Finset.range 256, ∑ j ∈ Finset.range k, column b (5+j) :=
    (Finset.sum_congr rfl last).trans Finset.sum_comm
  rewrite [count]
  exact parts 60555267 k (fun t => edgeVisits t (inspection 320))
    _ _ _ common one extras

private def outside (k : ℕ) (f : ℕ → ℕ) :=
  f 4 + ((List.range k).map fun j => f (5+j)).sum +
    (666108475 + 11*k) * (f 2 + (60555248+k) * f 3)

/-- The label count is k+3. The index g numbers groups of four batches. -/
def portion (k g : ℕ) :=
  charge (4*g) + ∑ i ∈ Finset.range 4, outside k (column (4*g+i))

theorem grid_partition (k : ℕ) (hk : k < 4) :
    Layout.gridInspections 2 (k+3) = ∑ g ∈ Finset.range 64, portion k g := by
  let d := 666108475 + 11*k
  have width : 320+d = Layout.width 2 (k+3) := by
    change 320+(666108475+11*k) = 11 * (6*11+(k+3+1+60555264+11))
    omega
  have split : Layout.gridInspections 2 (k+3) =
      Layout.gridVisits 2 (k+3) (inspection 320) + d * Layout.gridVisits 2 (k+3) negative := by
    unfold Layout.gridInspections Layout.gridVisits
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have inside := Finset.mem_range.mp hj
    change j < k+3+1+60555264 at inside
    have h := visitsSum_widen_of_range (edge_word_range (t := j+1) (by omega)) d
    rw [width] at h
    exact h
  have four (f : ℕ → ℕ) : (∑ b ∈ Finset.range 256, f b) =
      ∑ g ∈ Finset.range 64, ∑ i ∈ Finset.range 4, f (4*g+i) := by
    refine (Det.sum_blocks 4 64 f).trans ?_
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.add_comm i]
  rewrite [split, short k hk, negatives]
  unfold portion charge
  conv_rhs => rw [Finset.sum_add_distrib]
  rewrite [← four (fun b => Residue.batch Dyadic.price b),
    ← four (fun b => outside k (column b)), Nat.add_assoc]
  have adjust : (∑ b ∈ Finset.range 256, outside k (column b)) =
      ((∑ b ∈ Finset.range 256, column b 4) +
        ∑ b ∈ Finset.range 256, ∑ j ∈ Finset.range k, column b (5+j)) +
      d * (∑ b ∈ Finset.range 256, (column b 2 + (60555248+k) * column b 3)) := by
    unfold outside
    rewrite [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [sum_range_list, d]
  rewrite [adjust]
  rfl

def correction (k b : ℕ) :=
  overhead b + ((List.range 4).map fun i => outside k (Residue.sample (b+i))).sum

theorem portion_eq (k : ℕ) (hk : k < 4) (g : Fin 8) {r p : ℕ}
    (start : 4*r = first g) (bits : Tails.Span (4*r) 4 p) :
    portion k r = p + correction k (4*r) := by
  have agree (i : ℕ) (hi : i ∈ Finset.range 4) :
      outside k (column (4*r+i)) = outside k (Residue.sample (4*r+i)) := by
    have test := (checked g ⟨i, Finset.mem_range.mp hi⟩).1
    rw [← start] at test
    have col (j : ℕ) (hj : j < 10) :
        column (4*r+i) j = Residue.sample (4*r+i) j :=
      of_decide_eq_true (List.all_eq_true.mp test j (List.mem_range.mpr hj))
    unfold outside
    rewrite [col 2 (by decide), col 3 (by decide), col 4 (by decide)]
    have last : ((List.range k).map fun j => column (4*r+i) (5+j)) =
        (List.range k).map fun j => Residue.sample (4*r+i) (5+j) :=
      List.map_congr_left fun j hj => col (5+j) (by have := List.mem_range.mp hj; omega)
    rw [last]
  rw [start] at bits
  have price := charge_eq g bits
  rw [← start] at price
  rw [portion, price, Finset.sum_congr rfl agree, correction, sum_range_list,
    Nat.add_comm (overhead _) p, Nat.add_assoc]

end HasseCounting.Stack.Minor.Sparse
