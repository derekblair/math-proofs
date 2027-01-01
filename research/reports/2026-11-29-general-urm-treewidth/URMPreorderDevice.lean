import URMPreorderPeak

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder
open Forest.Stream.Returns (Head)
open Forest.Stream.OperandTape (vacate vacate_length)
open Sequential.Serial.Ribbon.Spindle (cells)
variable {b d : ℕ}

/-- No bank-valued field. The two meters separate traffic on the
active tape from charges already present in the preorder scan. -/
structure Device where
  busy : Bool
  active : Head
  input : Head
  out : List Bool
  saved : Head
  cost : ℕ
  traffic : ℕ

def word (r : Bank b d) : Head := ⟨(image r).reverse,[]⟩

theorem read_active (r : Bank b d) :
    restore b d (word r) = (r,⟨[],image r⟩,3*width b d) := by
  simpa only [word,List.append_nil] using restore_eq r [] []

theorem write_active (r : Bank b d) (f : List Bool) (fits : f.length ≤ width b d) :
    save r ⟨[],f⟩ = (word r,2*width b d) := by
  have empty : vacate (image r) f = [] := by
    apply List.length_eq_zero_iff.mp
    rw [vacate_length,image_length]
    omega
  rw [save_eq,empty,List.append_nil] <;> rfl

def encode (v : Cursor b d) (p : ℕ) : Device :=
  ⟨v.bank.isSome,word (v.bank.getD (blank b d)),v.input,v.out,v.saved,v.cost,p⟩

def load (r : Bank b d) (h : Head) (g : List Bool) : Device :=
  let w := save r ⟨[],[]⟩
  ⟨true,w.1,h,[],⟨[],g⟩,0,w.2⟩

theorem load_eq (r : Bank b d) (h : Head) (g : List Bool) :
    load r h g = encode (beginAt r h g) (2*width b d) := by
  rw [load,write_active r [] (Nat.zero_le _)] <;> rfl

/-- One full read, decode, node dispatch and overwrite. A final
leaf writes the blank bank. Each extra maintenance cycle, if
requested after stopping, also gets charged in full. -/
def cycle (b d : ℕ) (x : Device) : Device :=
  let r := restore b d x.active
  let v := step (⟨if x.busy then some r.1 else none,x.input,x.out,x.saved,x.cost⟩ : Cursor b d)
  let y := save (v.bank.getD (blank b d)) r.2.1
  ⟨v.bank.isSome,y.1,v.input,v.out,v.saved,v.cost,x.traffic+r.2.2+y.2⟩

theorem cycle_eq (v : Cursor b d) (p : ℕ) :
    cycle b d (encode v p) = encode (step v) (p+5*width b d) := by
  have status (o : Option (Bank b d)) :
      (if o.isSome then some (o.getD (blank b d)) else none) = o := by cases o <;> rfl
  have overwrite (x y : Bank b d) :
      save x ⟨[],image y⟩ = (word x,2*width b d) :=
    write_active x _ (image_length y).le
  simp only [cycle,encode,read_active,status,overwrite]
  rw [show p+3*width b d+2*width b d = p+5*width b d by omega]

def drive (b d : ℕ) : ℕ → Device → Device
  | 0, v => v
  | i+1, v => drive b d i (cycle b d v)

theorem drive_eq (n : ℕ) (v : Cursor b d) (p : ℕ) :
    drive b d n (encode v p) = encode (run n v) (p+5*(n*width b d)) := by
  induction n generalizing v p with
  | zero => simp [drive,run]
  | succ n ih =>
    rw [drive,cycle_eq,ih,run,Nat.succ_mul n (width b d)]
    congr 1 <;> omega

theorem active_cells (n : ℕ) (r : Bank b d) (h : Head) (g : List Bool) :
    cells (drive b d n (load r h g)).active = width b d := by
  simp only [load_eq,drive_eq,encode,word,cells,List.length_reverse,image_length,
    List.length_nil,add_zero]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.read_active
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.write_active
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.load_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.cycle_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.drive_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.active_cells
