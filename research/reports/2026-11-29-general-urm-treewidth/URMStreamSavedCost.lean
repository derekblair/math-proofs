import URMStreamSavedFields
import URMStreamReturnSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns
open KeyBits.Canon Linker Linker.Producer Selector
variable {b k w h n m : ℕ}

/-- One write, one read, and for each header bit a scratch write
and read, two scratch moves, an input decision and a pop decision. -/
def savePrice (xs : Entries w h n m) :=
  2*(savedBits xs).length + 6*(xs.length+1)

theorem savePrice_eq (xs : Entries w h n m) (s : List Bool) :
    let a := stash xs s
    let z := reload w h n m a.1
    a.2 + z.value.reads + z.traffic + z.control = savePrice xs := by
  simp only [stash,Sequential.emit_spec,reload_eq,savePrice]
  omega

/-- Only a left result at a binary node waits on the operand stack. -/
def waiting : Script b w n m → Buffer w h n m → ℕ
  | .leaf _ _, _ => 0
  | .one c _ _, buf => waiting c buf
  | .two l r _ _, buf =>
    let a := assemble l buf
    waiting l buf + waiting r a.value.buf + savePrice a.value.rows

theorem place_rows (buf : Buffer w h n m) (k : List Bool) (x : Operand w h n m)
    (xs : Entries w h n m) :
    (placeBits buf k x xs).value.rows.length ≤ xs.length+1 := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    obtain ⟨j,y⟩ := a
    rw [placeBits]
    split <;> simp only [List.length_cons] <;> omega

theorem fold_rows (buf : Buffer w h n m) (xs : List (Payload b × Linker.Task w h n m)) :
    (foldBits buf xs).value.rows.length ≤ xs.length := by
  unfold foldBits
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    obtain ⟨u,j⟩ := a
    rw [foldWith,List.length_cons]
    exact (place_rows _ _ _ _).trans (Nat.succ_le_succ ih)

theorem local_rows (buf : Buffer w h n m) (us : List (Payload b))
    (js : List (Linker.Task w h n m)) :
    (Linker.node buf us js).value.rows.length ≤ us.length := by
  apply (fold_rows buf (List.zip us js)).trans
  rw [List.length_zip]
  exact min_le_left _ _

theorem assembled_rows (n m : ℕ) (o : Outline b k) (buf : Buffer ((k+1)+(k+1)) h n m) :
    (assemble (description n m o) buf).value.rows.length ≤ 2^attemptBits b := by
  have rows (t : Tree b) : (rawInput m t).length ≤ 2^attemptBits b := by
    rw [← raw_payloads,List.length_map]
    exact (TableTape.Raw.emissions_visits m t).trans
      ((localVisits_le (base m : Word m) t).trans (attempts_power b))
  cases o <;> simp only [description,assemble,chargeEarlier] <;>
    exact (local_rows _ _ _).trans (rows _)

def saveLimit (w h n m : ℕ) := 16 + 2*argWidth w h n m

theorem price_limit (xs : Entries w h n m) (le : xs.length ≤ 2^attemptBits b) :
    savePrice xs ≤ saveLimit w h n m * 2^attemptBits b := by
  have pos : 0 < (2 : ℕ)^attemptBits b := by positivity
  have hmul := Nat.mul_le_mul_right (argWidth w h n m) le
  rw [savePrice,saved_length,saveLimit,add_mul,mul_assoc,mul_comm (argWidth w h n m)]
  omega

theorem waiting_limit (n m : ℕ) (o : Outline b k) (buf : Buffer ((k+1)+(k+1)) h n m) :
    waiting (description n m o) buf ≤
      saveLimit ((k+1)+(k+1)) h n m * (total (fun _ => 1) (openTree o) * 2^attemptBits b) := by
  induction o generalizing buf with
  | leaf => exact Nat.zero_le _
  | add x c ih | drop x c ih | edge x _ _ c ih =>
    simp only [description,waiting,openTree,total,add_mul,one_mul,mul_add]
    exact (ih buf).trans (Nat.le_add_right _ _)
  | join l r il ir =>
    simp only [description,waiting,openTree,total,add_mul,one_mul,mul_add]
    exact Nat.add_le_add (Nat.add_le_add (il buf) (ir _))
      (price_limit _ (assembled_rows n m l buf))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.savePrice_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.place_rows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.fold_rows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.local_rows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.assembled_rows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.price_limit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.waiting_limit
