import MathProofs.DyadicRank.FactorTree

/-! A single measured builder. The slot count includes the Gram
arrays, the final overlap rectangles and both input and output ID
vectors. The prime bank is built once for the whole order. -/
noncomputable section
namespace DyadicRank.Cache
open Arena Route Sparse PrimeTable
variable {n : ℕ}

def bankLimit (n : ℕ) := searchLimit (ceiling n (limit (Fin n)))

def bankBudget (n : ℕ) :=
  let L := bankLimit n
  searchColumns L + ((Nat.clog 2 L+4)*L+3) * (1+2*PrimeTable.width L)

def bankCharge (n : ℕ) :=
  let L := bankLimit n
  (bank n (limit (Fin n))).2 + transfers L * (1+2*PrimeTable.width L)

theorem bank_le (n : ℕ) : bankCharge n ≤ bankBudget n :=
  Nat.add_le_add (columns_le _) (Nat.mul_le_mul_right _ (transfers_le _))

def charge (w : ℕ) (o : Order (Fin n)) (v : Image n)
    (z : Trace n (depth o) o.vertices) :=
  (v.mem.ticks+z.bill.reads)*traffic w + z.bill.adder + z.bill.algebra +
    z.slots*bits (limit (Fin n)) + bankCharge n

def allowance (o : Order (Fin n)) (N : Input n) (r : ℕ) : ℝ :=
  transferBudget o N r +
    3*(accessBound N r + directoryFee (height n))*bits (limit (Fin n)) + bankBudget n

theorem charge_le (o : Order (Fin n)) (N : Input n) (r : ℕ) (hr : 1 ≤ r)
    (h : bounded (host N) r (depth o) o.vertices) :
    let v := restore n (Arena.compile o N)
    let z := prepare (shared n) v.mem (depth o) o.vertices v.root
    (charge (word n (Arena.entries N)) o v z : ℝ) ≤ Cache.allowance o N r := by
  let v := restore n (Arena.compile o N)
  let z := prepare (shared n) v.mem (depth o) o.vertices v.root
  have t : Ready o N v := (compiled o N).1
  have he : z.bill = visit v.mem (depth o) o.vertices v.root := prepare_bill t.tree
  have ht : (z.bill.reads : ℝ) ≤ accessBound N r + directoryFee (height n) := by
    rw [he,(visit_spec _ _ _ _ _ t.tree).1,Nat.cast_add,
        show directoryFee (depth o) = directoryFee (height n) by rw [depth_eq]]
    exact add_le_add (order_access N o r hr h) le_rfl
  have hs : (z.slots : ℝ) ≤ 3*(accessBound N r + directoryFee (height n)) := by
    refine (Nat.cast_le.mpr (prepare_slots t.tree (shared n))).trans ?_
    change ((3*z.bill.reads:ℕ) : ℝ) ≤ _
    push_cast
    exact mul_le_mul_of_nonneg_left ht (by norm_num)
  change (charge _ o v z : ℝ) ≤ _
  have hc : charge (word n (Arena.entries N)) o v z = measured (word n (Arena.entries N)) o v +
      z.slots*bits (limit (Fin n)) + bankCharge n := by
    rw [charge,he]
    rfl
  rw [hc,Nat.cast_add,Nat.cast_add,Nat.cast_mul]
  exact add_le_add (add_le_add (measured_le o N r hr h)
    (mul_le_mul_of_nonneg_right hs (by positivity))) (Nat.cast_le.mpr (bank_le n))

end DyadicRank.Cache
