import HassePathPower
import HasseAffineRows

/-! Skip whole tape blocks. All offsets are in original transitions.
Only the specification uses lists of individual bits. -/
namespace HasseCounting.Stack.Replay.Batch

private def fixedSpan (n : ℕ) : Span := ⟨n,0⟩

private theorem fixed_size (n : ℕ) : (fixedSpan n).size 0 = n := by
  simp [Span.size,Span.val,fixedSpan]

def cutTape : Tape → ℕ → Tape
  | [], _ => []
  | (b,a) :: t, n =>
    if n < a.size 0 then (b,fixedSpan (a.size 0 - n)) :: t
    else cutTape t (n - a.size 0)

theorem cutTape_bits (t : Tape) (n : ℕ) :
    bitsAt 0 (cutTape t n) = (bitsAt 0 t).drop n := by
  induction t generalizing n with
  | nil => simp [cutTape,bitsAt]
  | cons x t ih =>
    obtain ⟨b,a⟩ := x
    have len (p : ℕ) : (List.replicate p b).length = p := by rw [List.length_replicate]
    rw [cutTape,bitsAt]
    split
    · rename_i lt
      have splitBits : List.replicate (a.size 0) b =
          List.replicate n b ++ List.replicate (a.size 0-n) b := by
        rw [← List.replicate_add,Nat.add_sub_of_le lt.le]
      rw [bitsAt,fixed_size,splitBits,List.append_assoc,
        List.drop_left' (len n)]
    · rename_i ge
      have skip : ∀ xs : List Bool, xs.drop n = (xs.drop (a.size 0)).drop (n-a.size 0) := by
        intro xs
        rw [List.drop_drop,Nat.add_sub_of_le (not_lt.mp ge)]
      rw [ih,skip (List.replicate (a.size 0) b ++ bitsAt 0 t),
        List.drop_left' (len (a.size 0))]

private def editTape (d : Fin 5) (n : ℕ) (t : Tape) : Tape :=
  if d.val < 3 then cutTape t n
  else if n = 0 then t else push 0 (fixedSpan n) (decide (d.val = 4)) t

private theorem edit_tape (d : Fin 5) (n : ℕ) (t : Tape) :
    bitsAt 0 (editTape d n t) = editBits d n (bitsAt 0 t) := by
  rw [editTape,editBits]
  by_cases pop : d.val < 3
  · rw [ite_eq_left pop,ite_eq_left pop,cutTape_bits]
  · rw [ite_eq_right pop,ite_eq_right pop]
    by_cases z : n = 0
    · subst n; rw [ite_eq_left rfl] <;> rfl
    · have pos : 0 < (fixedSpan n).val 0 := by simp [fixedSpan,Span.val]; omega
      rw [ite_eq_right z,push_bits le_rfl pos,fixed_size]

variable {K : Type} [DecidableEq K]

def powerFile (n : ℕ) : Path K → File K → File K
  | [], v => v
  | (k,d) :: ds, v => powerFile n ds (writeTape k (editTape d n (read k v)) v)

theorem powerFile_eq (n : ℕ) (ds : Path K) (v : File K) :
    memory (powerFile n ds v) 0 = power n ds (memory v 0) := by
  induction ds generalizing v with
  | nil => rfl
  | cons x ds ih =>
    obtain ⟨k,d⟩ := x
    rw [powerFile,ih,memory_write,edit_tape,power] <;> rfl

/-- Specialize the row before applying the column offset. Offset zero
also serves instructions with several operations on the same key. -/
def columnFile (v : File K) (ds : Path K) (i j : ℕ) :=
  let s := mapFile (Span.fixAt i) v
  if j = 0 then s else powerFile j ds s

theorem columnFile_eq (v : File K) (ds : Path K) (i j : ℕ) :
    memory (columnFile v ds i j) 0 = power j ds (memory v i) := by
  simp only [columnFile]
  split
  · rename_i z
    rw [z,power_zero,specialize]
  · rw [powerFile_eq,specialize]

end HasseCounting.Stack.Replay.Batch
