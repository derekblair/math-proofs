import HasseEdgeBankPrice

/-! One ordinary table is written for every selected column. The
substitution changes only the matching column, with one additional row
decode per equation. Factor the total before doing any reductions. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Write
open SystemTables Odometer CoMoMRecursiveEvaluator CoMoMSquareSystem
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

abbrev Address := Fin (order 6 2)
abbrev units := fun _ : Fin 6 => 1
abbrev col (p : Address) := (columnIndex 6 2).symm p
abbrev eqn (q : Address) := (rowIndex 6 2 (by decide)).symm q

def columnCharge (p : Address) := decodeColumnTicks 6 2 p.val + saveColumnTicks (col p)
def rowCharge (q : Address) := decodeRowTicks 6 2 q.val

def ordinary (w : ℕ) (p q : Address) := ordinaryTicks w 2 units (col p) (eqn q)

def rhs (w : ℕ) (q : Address) :=
  let u := (splitRow 6 2 (eqn q)).1
  3*(ulist (digitsOf u.val)).length+3 + Dot.atOffsetTicks w 2 units u.val +
    scaledTicks w 2 0 (eqn q)

def fixed (j : ℕ) (k : Fin 6) :=
  measureTicks 6 2 j + 57629 + 28392 * suspendTicks 6 2 j +
    168 * (∑ p : Address, markTicks 6 2 j k.val p.val)

def common (w : ℕ) :=
  140952*(w+1) + 169176 + 168 * (∑ p, columnCharge p) + 169 * (∑ q, rowCharge q) +
    (∑ p, ∑ q, ordinary w p q) + ∑ q, rhs w q

private theorem size : (Finset.univ : Finset Address).card = 168 := by
  rw [Finset.card_univ, Fintype.card_fin, edge_order]

private theorem setup (f : Address → Address → ℕ) :
    populateTicks (order 6 2) (reverseVisits f) = 57629 + ∑ p, ∑ q, f p q := by
  rw [populate_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_const, size, smul_eq_mul]
  -- omega distinguishes the two spellings of the double sum.
  rw [show (∑ x : Address, ∑ x_1, f x x_1) = (∑ p : Address, ∑ q, f p q) from rfl]
  have h := edge_order
  omega

private theorem oneColumn (w j : ℕ) (k : Fin 6) (p x : Address)
    (address : x.val = (blocks 6 2).idxOf (roundOffset 6 2 j)*6+k.val) :
    (∑ q, recordTicks (r := 2) w 2 0 j units k p q) +
        (if p = x then 168*((w+1)+1) else 0) =
      168 * suspendTicks 6 2 j + 168 * columnCharge p + (∑ q, rowCharge q) +
        (∑ q, ordinary w p q) + 168 * markTicks 6 2 j k.val p.val +
        168 * (5*(w+1)+6) +
        (if p = x then 168 * suspendTicks 6 2 j + (∑ q, rowCharge q) + ∑ q, rhs w q else 0) := by
  have hit : p.val = (blocks 6 2).idxOf (roundOffset 6 2 j)*6+k.val ↔ p = x := by
    rw [Fin.ext_iff, address]
  have left (q : Address) :
      leftTicks (r := 2) w 2 j units (by decide) p q =
        suspendTicks 6 2 j + columnCharge p + rowCharge q + ordinary w p q := by
    simp only [leftTicks, readBothTicks, columnCharge, rowCharge, ordinary, col, eqn]
    omega
  have right (q : Address) :
      rightTicks (r := 2) w 2 0 j units (by decide) q =
        suspendTicks 6 2 j + rowCharge q + rhs w q := by
    simp only [rightTicks, readRightTicks, rowCharge, rhs, eqn]
    omega
  simp only [recordTicks, pairTicks, dispatchWordTicks, decide_eq_true_eq, hit, left, right]
  by_cases e : p = x
  · simp only [ite_eq_left e, Finset.sum_add_distrib, Finset.sum_const, size, smul_eq_mul]
    rw [show (∑ x : Address, rowCharge x) = (∑ q : Address, rowCharge q) from rfl,
      show (∑ x : Address, ordinary w p x) = (∑ q : Address, ordinary w p q) from rfl,
      show (∑ x : Address, rhs w x) = (∑ q : Address, rhs w q) from rfl]
    omega
  · simp only [ite_eq_right e, Finset.sum_add_distrib, Finset.sum_const, size, smul_eq_mul]
    rw [show (∑ x : Address, rowCharge x) = (∑ q : Address, rowCharge q) from rfl,
      show (∑ x : Address, ordinary w p x) = (∑ q : Address, ordinary w p q) from rfl]
    omega

private theorem atTarget (w j : ℕ) (k : Fin 6) (ok : (tuple 6 2 j).sum ≤ 6) :
    edgeWriterAt w j k = fixed j k + common w := by
  let idx : Unknown (Alphabet 2) (Fin 6) :=
    (k, ⟨roundOffset 6 2 j, by rwa [Fintype.card_fin, roundDegree]⟩)
  let x := columnIndex 6 2 idx
  have address : x.val = (blocks 6 2).idxOf (roundOffset 6 2 j)*6+k.val := columnIndex_val idx
  have h := Finset.sum_congr (show (Finset.univ : Finset Address) = Finset.univ from rfl)
    (fun p _ => oneColumn w j k p x address)
  have one (c : ℕ) : (∑ p, if p = x then c else 0) = c := by simp
  simp only [Finset.sum_add_distrib, Finset.sum_const, size, smul_eq_mul, one,
    ← Finset.mul_sum] at h
  rw [show (∑ x : Address, ∑ q, recordTicks w 2 0 j units k x q) =
      (∑ p : Address, ∑ q, recordTicks w 2 0 j (fun x => 1) k p q) from rfl,
    show (∑ i : Address, columnCharge i) = (∑ p : Address, columnCharge p) from rfl,
    show (∑ i : Address, markTicks 6 2 j ↑k ↑i) = (∑ p : Address, markTicks 6 2 j ↑k ↑p) from rfl,
    show (∑ x : Address, ∑ q, ordinary w x q) = (∑ p : Address, ∑ q, ordinary w p q) from rfl] at h
  rw [edgeWriterAt, writerTicks, setup]
  unfold common fixed
  generalize hr : (∑ p : Address, ∑ q, recordTicks w 2 0 j (fun x => 1) k p q) = R at h ⊢
  omega

def fixedTotal :=
  ∑ j ∈ Finset.range ((6+1)^2), if (tuple 6 2 j).sum ≤ 6 then ∑ k, fixed j k else 0

theorem split_total (w : ℕ) : edgeWriters w = fixedTotal + 168 * common w := by
  have sum (j : ℕ) :
      (if (tuple 6 2 j).sum ≤ 6 then ∑ k, edgeWriterAt w j k else 0) =
        (if (tuple 6 2 j).sum ≤ 6 then ∑ k, fixed j k else 0) +
        (if (tuple 6 2 j).sum ≤ 6 then 6*1 else 0) * common w := by
    by_cases ok : (tuple 6 2 j).sum ≤ 6
    · simp only [ite_eq_left ok, fun k => atTarget w j k ok, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_one]
    · simp only [ite_eq_right ok, Nat.zero_mul, Nat.add_zero]
  rw [← edge_slot_counts.1]
  simp only [edgeWriters, sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    fixedTotal, Clock.chargedSlots]

end HasseCounting.Stack.SampleSweep.Segment.Write
