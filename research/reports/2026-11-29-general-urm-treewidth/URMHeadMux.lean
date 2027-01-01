import URMSequentialSweep

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
open Routing
variable {n m d : ℕ}

def muxBit (a x y : Bool) := Bool.xor y (a && Bool.xor x y)

theorem muxBit_eq (a x y : Bool) : muxBit a x y = if a then x else y := by
  cases a <;> cases x <;> cases y <;> rfl

structure Mixed where
  bits : List Bool
  gates : ℕ
  extra : ℕ

/-- Both ordered input tapes end at the same position. Test for the
end, read and advance both heads, then push one bit on scratch.
The selector stays in finite control for the whole pass. -/
def mix (a : Bool) : List Bool → List Bool → List Bool → ℕ → ℕ → Mixed
  | x::xs, y::ys, s, g, p => mix a xs ys (muxBit a x y::s) (g+3) (p+7)
  | _, _, s, g, p => ⟨s,g,p+1⟩

theorem mix_eq (a : Bool) (x y : Bus d) (s : List Bool) (g p : ℕ) :
    mix a (List.ofFn x) (List.ofFn y) s g p =
      ⟨(List.ofFn (if a then x else y)).reverse ++ s,g+3*d,p+7*d+1⟩ := by
  induction d generalizing s g p with
  | zero => simp only [List.ofFn_zero,mix,List.reverse_nil,List.nil_append,mul_zero,add_zero]
  | succ d ih =>
    cases a <;>
      simp only [List.ofFn_succ,mix,muxBit_eq,Bool.false_eq_true,if_false,
        if_pos (rfl : true = true),List.reverse_cons,List.append_assoc,List.singleton_append] at ih ⊢
      <;> rw [ih] <;> congr 1 <;> omega

/-- Restore port order by a second pass. Each iteration tests for
the end, pops one bit and pushes it on the output tape. -/
def restore : List Bool → List Bool → ℕ → List Bool × ℕ
  | [], t, p => (t,p+1)
  | x::xs, t, p => restore xs (x::t) (p+5)

theorem restore_eq (xs t : List Bool) (p : ℕ) :
    restore xs t p = (xs.reverse ++ t,p+5*xs.length+1) := by
  induction xs generalizing t p with
  | nil => rfl
  | cons x xs ih =>
    simp only [restore,ih,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    congr 1 <;> omega

theorem mix_cell (a : Bool) (x y : Cell n m) (p : ℕ) :
    mix a (record (cellLayout n m) x) (record (cellLayout n m) y) [] 0 p =
      ⟨(record (cellLayout n m) (blend a x y).value).reverse,
        (blend a x y).gates,p+7*cellBits n m+1⟩ := by
  simp only [record,mix_eq,List.append_nil,zero_add,blend_gates,blend_value]
  cases a <;> rfl

/-- Supply both words from ordered ports, read the selector once
and deliver the entire result, including the data of an absent cell.
Each port transfer includes the corresponding head movement. -/
def run (a : Bool) (x y : Cell n m) : Output (Cell n m) × ℕ :=
  let port := cellLayout n m
  let l := emit [] (record port x)
  let r := emit [] (record port y)
  let z := mix a l.1 r.1 [] 0 (2+2*l.2+2*r.2)
  let t := restore z.bits [] z.extra
  let u := fetch port t.1
  (⟨u.value,z.gates⟩,t.2+2*u.reads)

theorem run_eq (a : Bool) (x y : Cell n m) :
    run a x y = (blend a x y,18*cellBits n m+4) := by
  have size (v : Cell n m) : (record (cellLayout n m) v).length = cellBits n m :=
    List.length_ofFn
  have read (v : Cell n m) :
      fetch (cellLayout n m) (record (cellLayout n m) v) = ⟨v,[],cellBits n m⟩ := by
    simpa only [List.append_nil] using fetch_record (cellLayout n m) v []
  have price (c : ℕ) : 2+2*c+2*c+7*c+1+5*c+1+2*c = 18*c+4 := by omega
  simp only [run,emit_spec,List.append_nil,size,mix_cell,restore_eq,List.reverse_reverse,
    List.length_reverse,read,price] <;> rfl

def switch (a : Bool) (x y : Cell n m) : Output (Cell n m) := (run a x y).1

theorem switch_eq (a : Bool) (x y : Cell n m) : switch a x y = blend a x y := by
  rw [switch,run_eq]

theorem extra_le (a : Bool) (x y : Cell n m) :
    (run a x y).2 ≤ 8*(switch a x y).gates := by
  simp only [run_eq,switch_eq,blend_gates,muxPrice,cellBits]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.muxBit_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.mix_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.restore_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.mix_cell
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.run_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.switch_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.extra_le
