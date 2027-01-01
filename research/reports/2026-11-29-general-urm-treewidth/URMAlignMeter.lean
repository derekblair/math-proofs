import URMAlignCount

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
open KeyBits
open Sequential (pull_spec)
open Sequential.Serial (duplicate_eq forkFee)
open Sequential.Serial.Ribbon.Raw.Storage (portCopy portCopy_eq)

structure Measured where
  kept : List Bool
  rev : List Bool
  count : ℕ
  work : ℕ

/-- Measure by *length* after removing b(2+w) bits. This cut
usually crosses field boundaries. Only the first b bits are
interpreted, so neither endpoint values nor signs affect it. -/
def measure (b w : ℕ) (xs : List Bool) : Measured :=
  let u := portCopy xs
  let a := activity b u.made [] 0
  let h := skipBits (b*(1+w)) a.2.1 0
  let t := strides (3*w) h.1 (3*w)
  ⟨u.kept,a.1,t.1,u.extra+a.2.2+h.2+t.2.2⟩

def measureFee (b n m : ℕ) :=
  let w := fieldWidth b n m
  forkFee (rowWidth b n m)+(6*b+1)+(4*(b*(1+w))+1)+(6*(m*(1+3*w))+1)

theorem measured_mask (b w q : ℕ) (xs : List Bool) :
    enable q (measure b w xs).rev =
      ((positions b q).map (live (Sequential.pull b xs).value),3*q+5*b+2) := by
  simp only [measure,portCopy_eq,duplicate_eq,activity_eq,List.append_nil,enable_eq]

variable {b n m : ℕ}

theorem prefix_eq (x : Bus (rowWidth b n m)) :
    (Sequential.pull b (List.ofFn x)).value = rowMask b n m x ∧
      (Sequential.pull b (List.ofFn x)).rest.length = b*(1+fieldWidth b n m)+m*(1+3*fieldWidth b n m) := by
  have eq := payload_split (b := b) (n := n) (m := m) x
  simp only [flags_eq] at eq
  rw [eq,pull_spec]
  refine ⟨rfl,?_⟩
  rw [List.length_append,middle_length,Sequential.frames_length,span]
  ring

theorem measure_eq (x : Bus (rowWidth b n m)) :
    measure b (fieldWidth b n m) (List.ofFn x) =
      ⟨List.ofFn x,(List.ofFn (rowMask b n m x)).reverse,m,measureFee b n m⟩ := by
  let w := fieldWidth b n m
  let ys := (Sequential.pull b (List.ofFn x)).rest
  obtain ⟨a,len⟩ := prefix_eq (b := b) (n := n) (m := m) x
  change ys.length = b*(1+w)+m*(1+3*w) at len
  obtain ⟨sz,fee⟩ := skip_length (b*(1+w)) ys 0 (by omega)
  have h := strides_eq (3*w) m (skipBits (b*(1+w)) ys 0).1 (by omega)
  unfold ys w at fee h
  simp only [measure,portCopy_eq,duplicate_eq,activity_eq,List.append_nil,List.length_ofFn,
    a,fee,h,zero_add,measureFee]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.measured_mask
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.prefix_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.measure_eq
