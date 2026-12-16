import MathProofs.PolyspacePoset.Probes

/-! Physical layout of a labelled cell. Four unary fields and a
low-bit-first residue. A validity bit marks a populated cell. -/
namespace PolyspacePoset.Serial
open Machine
variable {n : ℕ} {p : Machine.Matrix n}

def binary : ℕ → ℕ → List Bool
  | 0,_ => []
  | k+1,x => decide (x%2 = 1) :: binary k (x/2)

def readBinary : List Bool → ℕ
  | [] => 0
  | b::bs => b.toNat + 2*readBinary bs

theorem binary_size (k x : ℕ) : (binary k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [binary,ih]

theorem read_binary {k x : ℕ} (h : x < 2^k) : readBinary (binary k x) = x := by
  induction k generalizing x with
  | zero => change 0 = x; rw [pow_zero] at h; omega
  | succ k ih =>
    rw [pow_succ'] at h
    rw [binary,readBinary,ih (by omega)]
    by_cases a : x%2 = 1 <;> simp [a] <;> omega

def fieldBits (n i : ℕ) := List.replicate i true ++ List.replicate (Machine.field n-i) false

theorem field_size {i : ℕ} (h : i ≤ Machine.field n) :
    (fieldBits n i).length = Machine.field n := by simp [fieldBits]; omega

theorem field_read (i : ℕ) : (fieldBits n i).count true = i := by
  have e : (List.replicate (Machine.field n-i) false).count true = 0 := by
    rw [List.count_eq_zero]; simp
  simp [fieldBits,e]

def tagCode : Option (Point p) → ℕ
  | none => 0
  | some x => x.index.val+1

def tagRead (p : Machine.Matrix n) : ℕ → Option (Point p)
  | 0 => none
  | i+1 => if h : i < n then some ⟨⟨i,h⟩⟩ else none

theorem tag_bound (a : Option (Point p)) : tagCode a ≤ Machine.field n := by
  cases a with
  | none => exact Nat.zero_le _
  | some x =>
    have := x.index.isLt
    unfold Machine.field
    rw [tagCode]
    omega

theorem tag_read (a : Option (Point p)) : tagRead p (tagCode a) = a := by
  cases a with
  | none => rfl
  | some x => simp [tagCode,tagRead,x.index.isLt]

structure Cell where
  full : Bool
  row : List Bool
  left : List Bool
  right : List Bool
  score : List Bool
  word : List Bool

def Cell.bits (r : Cell) :=
  r.row.length + r.left.length + r.right.length + r.score.length + r.word.length + 1

def writeCell (a : Index p × Word n) : Cell :=
  ⟨true,fieldBits n a.1.1,fieldBits n (tagCode a.1.2.1),fieldBits n (tagCode a.1.2.2.1),
    fieldBits n a.1.2.2.2,binary (digits n) a.2.val⟩

def readCell (p : Machine.Matrix n) (c : Cell) : Index p × Word n :=
  ((c.row.count true,tagRead p (c.left.count true),tagRead p (c.right.count true),
    c.score.count true),readBinary c.word)

theorem cell_roundtrip (a : Index p × Word n) : readCell p (writeCell a) = a := by
  have b : a.2.val < 2^digits n := ZMod.val_lt _
  simp only [readCell,writeCell,field_read,tag_read,read_binary b,ZMod.natCast_zmod_val]

theorem cell_size (a : Index p × Word n) (s : Short a.1) :
    (writeCell a).bits = recordBits n := by
  obtain ⟨h,k⟩ := s
  simp only [Cell.bits,writeCell,field_size (tag_bound _),binary_size,
    field_size (show a.1.1 ≤ Machine.field n by unfold Machine.field; omega),
    field_size (show a.1.2.2.2 ≤ Machine.field n by unfold Machine.field; omega)]
  unfold recordBits
  omega

def fileBits (xs : MatrixFile n (Point p)) := ((xs.map writeCell).map Cell.bits).sum

theorem file_roundtrip (xs : MatrixFile n (Point p)) :
    (xs.map writeCell).map (readCell p) = xs := by
  simp [List.map_map,Function.comp_def,cell_roundtrip]

theorem storage (xs : MatrixFile n (Point p)) (s : ∀ a ∈ xs, Short a.1) :
    fileBits xs = xs.length * recordBits n := by
  induction xs with
  | nil => simp [fileBits]
  | cons a xs ih =>
    change (writeCell a).bits + fileBits xs = _
    rw [cell_size a (s _ List.mem_cons_self),ih (fun x h => s _ (List.mem_cons_of_mem _ h)),
      List.length_cons,Nat.succ_mul,Nat.add_comm]

end PolyspacePoset.Serial
