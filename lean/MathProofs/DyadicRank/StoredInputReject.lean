import MathProofs.DyadicRank.StoredInputRun

/-! Even a malformed order stops after at most n+1 reads. This bound
does not need a graph promise or a witness for the contents of any
field. Words at or above n decode to the end marker. -/
noncomputable section
namespace DyadicRank.StoredInput
open Arena (Word)
open Batch (bits lt_two_pow)
open MomentStream (inputCost readWord)
open MomentPacked.Cursor (pull_eq)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr addAddr_eq)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank load)
variable {n A k : ℕ}

theorem step (d : Bank) (hk : k+bits n < 2^A) :
    readWord n d (addr A k) =
      ((MomentStream.decode n (load (bits n) k d)).1,addr A (k+bits n),inputCost A (bits n)) := by
  have he (v : Word (bits n)) : (MomentStream.decode n v).2 = bits n := by
    simp only [MomentStream.decode,TileController.below_spec _ _ _ v.isLt (lt_two_pow n)]
  simp only [readWord,pull_eq d hk,addAddr_eq,he,MomentStream.price,inputCost]

theorem row_fee (n m : ℕ) (d : Bank) (ha : k+m*bits n < 2^A) :
    let z := StoredRaw.row n d m (addr A k)
    z.1.length ≤ m ∧ z.2.2 = min m (z.1.length+1)*(inputCost A (bits n)+1) := by
  induction m generalizing k with
  | zero => simp [StoredRaw.row]
  | succ m ih =>
    rw [Nat.succ_mul] at ha
    have hk : k+bits n < 2^A := by omega
    obtain ⟨hl,hc⟩ := ih (k := k+bits n) (by omega)
    rw [StoredRaw.row,step d hk]
    cases (MomentStream.decode n (load (bits n) k d)).1 with
    | none =>
      simp only [List.length_nil]
      rw [show min (m+1) (0+1) = 1 by omega,Nat.one_mul]
      exact ⟨Nat.zero_le _,rfl⟩
    | some x =>
      simp only [List.length_cons]
      refine ⟨Nat.succ_le_succ hl,?_⟩
      have hm (i : ℕ) : min (m+1) (i+1) = min m i+1 := by omega
      rw [hc,hm,Nat.succ_mul]
      omega

theorem read_le (n e : ℕ) (d : Bank) :
    (read n e d).1.length ≤ n+1 ∧ (read n e d).2 ≤ price n e := by
  obtain ⟨hl,hc⟩ := row_fee n (n+1) d (k := MomentStream.size n e)
    (A := width n e) (lt_two_pow (size n e))
  exact ⟨hl,hc.trans_le (Nat.mul_le_mul_right _ (min_le_left _ _))⟩

theorem rejected (n e p r M : ℕ) (d : Bank) (hd : StoredThread.space n e ≤ d.size)
    (s : StoredIndex.Space) (x : StoredDispatch.Work) (l : ℕ) (u : Bank) (v : Bank × Bank × Bank)
    (i : ℕ) (scratch : Bank) (prev : StoredFast.OddBank 2 (WordSieve.bound n M p))
    (j : ℕ) (a : Bank) (bad : ¬ ((read n e d).1.length = n ∧ (read n e d).1.Nodup)) :
    let z := run n e p r M d hd s x l u v i scratch prev j a
    z.1 = false ∧ z.2.1 = a ∧ z.2.2 ≤ StoredOrder.fee n e := by
  obtain ⟨he,_,_,hc⟩ := StoredOrder.parse_spec ((size_le _ _).trans hd)
  have hn : (StoredOrder.parse n e d ((size_le _ _).trans hd)).1 = none := by
    cases h : (StoredOrder.parse n e d ((size_le _ _).trans hd)).1 with
    | none => rfl
    | some o => exact (bad (he.mp (by rw [h]; rfl))).elim
  dsimp only [run]
  rw [hn]
  refine ⟨rfl,rfl,hc.trans_le (Nat.add_le_add (read_le _ _ _).2 ?_)⟩
  unfold StoredOrder.cost
  rw [min_self]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_left _ _)) _) _

end DyadicRank.StoredInput
