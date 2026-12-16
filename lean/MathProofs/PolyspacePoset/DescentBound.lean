import MathProofs.PolyspacePoset.RecursiveCode
import MathProofs.PolyspacePoset.PackedReadout

/-! Instruction and address bounds for every fuel, including zero,
without a callback for either child or the combination operation. -/
namespace PolyspacePoset.Store
open Machine Serial Finset

variable {n a k : ℕ} {p : Machine.Matrix n} {v : Bool} {m : Memory} {q o : List (Point p)}
  {Q A : Finset (Point p)}

variable [PartialOrder (Point p)] [DecidableLT (Point p)]

variable (p) in
theorem descent_sum (k : ℕ) (Q A : Finset (Point p))
    (h : 2 ≤ Q.card) :
    initFee n + (2^Q.card*tryFee n + ∑ L ∈ ideals Q (Q.card/2), descentFee n * childWork k Q A L)
      ≤ descentFee n * work (numbered p) (k+1) Q A := by
  rw [work_split (numbered_nodup p) (fun x _ => numbered_all p x) h,Nat.mul_add,
    ← Finset.mul_sum,← Nat.add_assoc]
  apply Nat.add_le_add_right
  rw [Nat.mul_comm (descentFee n)]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (show initFee n + tryFee n ≤ descentFee n from
    Nat.le_add_right ..))
  rw [Nat.mul_add]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) _

theorem branch_run (ih : Implements v p k) (hq : Enumerates q Q) (ho : Enumerates o A)
    (size : Q.card+A.card ≤ n) (big : 2 ≤ Q.card) (pm : Reads v m p) (db : n*n ≤ a) :
    Returns m a (image (resultFile (k+1) q o).out)
      (descentFee n * work (numbered p) (k+1) Q A) (scratch n (k+1))
      (run (descendCode v p (k+1) q o a) m) := by
  have space := scratch_base n (k+1)
  unfold frameSize initFee at space
  have init : Stored p a (scratch n (k+1)) m (initFile n q o)
      (boardWrite q o (fun _ => constant n 0) a) (initFee n) :=
    ⟨collected_fits hq ho size _,(initial_board hq ho size).start.weaken le_rfl (by omega)⟩
  have r := enumerate_ok (d := Q.card/2) (u := tryFee n) pm db hq
    (fun l => tryCode v q o l (Q.card/2) (descendCode v p k) a) (attempt k q o)
    (fun L => descentFee n * childWork k Q A L) init
    (fun _ _ hl sub _ mat z f h => try_ok ih mat db hq ho hl sub size z f h)
  rw [resultFile,descend,descendCode,hq.length,ite_eq_right (by omega : Q.card ≠ 0),
    ite_eq_right (by omega : Q.card ≠ 1),ite_eq_right (by omega : Q.card ≠ 0),ite_eq_right (by omega : Q.card ≠ 1)]
  exact r.2.weaken (descent_sum p k Q A big) le_rfl

theorem leaf_bound (n i : ℕ) :
    choiceFee n + baseFee n ≤ descentFee n * 2^i :=
  (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (by positivity))

variable (v p) in
theorem descent_code (k : ℕ) : Implements v p k := by
  induction k with
  | zero =>
    intro q o Q A hq ho size m a _ _
    have space := scratch_base n 0
    unfold frameSize at space
    rw [descendCode,resultFile,descend,work,walk]
    exact (empty_code hq ho size).start.weaken
      ((Nat.le_add_left ..).trans (leaf_bound n Q.card)) (by omega)
  | succ k ih =>
    intro q o Q A hq ho size m a pm db
    have space := scratch_base n (k+1)
    unfold frameSize at space
    by_cases big : 2 ≤ Q.card
    · exact branch_run ih hq ho size big pm db
    by_cases small : Q.card = 0
    · simp only [resultFile,descend,descendCode,work,walk,hq.length,ite_eq_left small]
      exact (empty_code hq ho size).start.weaken
        ((Nat.le_add_left ..).trans (leaf_bound n Q.card)) (by omega)
    have one : Q.card = 1 := by omega
    simp only [resultFile,descend,descendCode,work,walk,hq.length,ite_eq_right small,ite_eq_left one]
    refine Returns.weaken ?_ (leaf_bound n Q.card) le_rfl
    apply before_code pm db q o (hq.length.le.trans (by omega))
      (ho.length.le.trans (by omega)) le_rfl (by omega)
    intro r hr
    exact (singleton_code (input_agree pm hr db) db hq ho size).start.weaken le_rfl (by omega)

theorem choice_size_poly : Poly choiceSize := (Poly.var.mul (.const 4)).add (.const 1)
theorem candidate_size_poly : Poly candidateSize :=
  ((Poly.const 1).add ((Poly.var.mul (((Poly.var.mul (.const 8)).add (.const 1)).add
    (.const 2))).add (.const 1))).add (.const 2)
theorem init_poly : Poly initFee := board_fee_poly (digits_poly.add (.const 1))

theorem descent_poly : Poly descentFee := by
  have choice : Poly choiceFee := Poly.var.mul (choice_size_poly.add (.const 1))
  have w := board_room_poly
  have merge : Poly (fun n => updateFee n 0 0 (refreshFee n)) :=
    (((Poly.const 0).add w).add ((Poly.const 0).add w)).add (refresh_poly.add w)
  exact (init_poly.add ((candidate_size_poly.add (.const 1)).add (choice.add merge))).add
    (choice.add base_poly)

theorem scratch_poly : Poly (fun n => scratch n n) := by
  have w := board_room_poly
  have frame : Poly frameSize :=
    ((((init_poly.add base_poly).add w).add choice_size_poly).add candidate_size_poly).add
      refresh_poly
  exact frame.add (Poly.var.mul (w.add (w.add w)))

end PolyspacePoset.Store
