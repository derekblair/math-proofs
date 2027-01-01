import MathProofs.HasseTreedepth.Hardness
import Mathlib.NumberTheory.Bertrand

/-! # Selecting distinct primes by scanning a bounded interval

The upper limit is inclusive. Each doubling of a positive bound
adds a new prime by Bertrand's postulate.
-/

namespace HasseJump.AnchorOrder
open HasseTreedepth Param

def scan (D B : ℕ) :=
  (List.range (B+1)).filter fun p => isPrimeB p && decide (D < p)

theorem mem_scan (D B p : ℕ) :
    p ∈ scan D B ↔ p.Prime ∧ D < p ∧ p ≤ B := by
  simp only [scan,List.mem_filter,List.mem_range,Bool.and_eq_true,isPrimeB_iff,
    decide_eq_true_eq,Nat.lt_succ_iff]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1⟩,fun h => ⟨h.2.2,h.1,h.2.1⟩⟩

theorem scan_nodup (D B : ℕ) : (scan D B).Nodup := List.nodup_range.filter _

theorem scan_grows {D B : ℕ} (pos : 0 < D) (le : D ≤ B) :
    (scan D B).length < (scan D (2*B)).length := by
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul B (by omega)
  rw [← List.toFinset_card_of_nodup (scan_nodup D B),
    ← List.toFinset_card_of_nodup (scan_nodup D (2*B))]
  refine Finset.card_lt_card ⟨?_,?_⟩
  · intro q h
    obtain ⟨prime,a,b⟩ := (mem_scan D B q).mp (List.mem_toFinset.mp h)
    exact List.mem_toFinset.mpr ((mem_scan D (2*B) q).mpr ⟨prime,a,by omega⟩)
  · intro back
    have hit := List.mem_toFinset.mpr ((mem_scan D (2*B) p).mpr ⟨hp,lt_of_le_of_lt le lo,hi⟩)
    exact lo.not_ge ((mem_scan D B p).mp (List.mem_toFinset.mp (back hit))).2.2

theorem scan_length (k : ℕ) {D : ℕ} (pos : 0 < D) : k ≤ (scan D (2^k*D)).length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have le : D ≤ 2^k*D := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    rw [pow_succ',Nat.mul_assoc]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (scan_grows pos le))

def selected (k D : ℕ) (i : Fin k) := (scan D (2^k*D)).getD i.val 0

theorem selected_spec (k : ℕ) {D : ℕ} (pos : 0 < D) :
    (∀ i, (selected k D i).Prime) ∧ Function.Injective (selected k D) ∧
    (∀ i, D < selected k D i) ∧ (∀ i, selected k D i ≤ 2^k*D) := by
  have enough := scan_length k pos
  let xs := scan D (2^k*D)
  let atIndex : Fin k → Fin xs.length := fun i => ⟨i.val,lt_of_lt_of_le i.isLt enough⟩
  have eq (i : Fin k) : selected k D i = xs.get (atIndex i) :=
    List.getD_eq_getElem xs 0 (atIndex i).isLt
  have ok (i : Fin k) := (mem_scan D (2^k*D) (selected k D i)).mp
    (by rw [eq]; exact List.get_mem xs (atIndex i))
  refine ⟨fun i => (ok i).1,?_,fun i => (ok i).2.1,fun i => (ok i).2.2⟩
  intro i j h
  rw [eq i,eq j] at h
  have same : atIndex i = atIndex j := (scan_nodup D (2^k*D)).get_inj_iff.mp h
  have values := congrArg (fun t : Fin xs.length => t.val) same
  exact Fin.ext values

theorem pts_scan {M : CostModel} : PTS M fun x : ℕ × ℕ => scan x.1 x.2 := by
  have test : PT M fun q : ℕ × ℕ => isPrimeB q.2 && decide (q.1 < q.2) :=
    PT.and (PTS.snd.comp (PTS.of_bool pt_isPrimeB)).1 (PTS.lt PTS.fst PTS.snd)
  exact (PTS.fst.pair (PTS.range' (PTS.snd.add (PTS.const 1)))).comp (PTS.filter test)

end HasseJump.AnchorOrder
