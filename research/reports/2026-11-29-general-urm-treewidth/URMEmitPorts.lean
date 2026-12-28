import URMEmitJoin
import URMRibbonExact

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
open Stream.Returns (Head getBit putBit)
open Sequential.Serial.Ribbon.Spindle (cells)
open Sequential.Serial.Memory.Frame (marks marks_succ)

open KeyBits Routing
open Sequential (frames frames_cons record pull_spec)
open Sequential.HeadTape (Cursor draw draw_spec)
open Sequential.Serial.Ribbon (vector_lossless split_draw)

/-- A vector of one-bit words occupies exactly one raw mask. -/
def maskBits {b : ℕ} (x : Fin b → Bus 1) := (indices b).map (fun i => x i 0)

theorem mask_record {b : ℕ} (x : Fin b → Bus 1) :
    maskBits x = frames (raw 1) x := by
  simp only [maskBits,indices,List.map_ofFn,Function.comp_def]
  induction b with
  | zero =>
    change List.ofFn (fun i : Fin 0 => x i 0) = List.ofFn (zero 0)
    simp only [List.ofFn_zero]
  | succ b ih =>
    have one (u : Bus 1) : record (raw 1) u = [u 0] := by
      rw [record,List.ofFn_succ,List.ofFn_zero] <;> rfl
    rw [List.ofFn_succ,frames_cons,one,List.singleton_append,← ih]

theorem mask_parse (b : ℕ) (x : Bus (spanBits 1 b)) :
    maskBits (((raw 1).vector b).parse x) = List.ofFn x := by
  rw [mask_record]
  exact congrArg List.ofFn (vector_lossless (p := raw 1) (fun _ => rfl) b x)

theorem full_draw {d : ℕ} (x : Bus d) : (draw d ⟨[],List.ofFn x⟩).1 = x := by
  have eq := pull_spec d x []
  rw [List.append_nil] at eq
  rw [(draw_spec _ _).1] <;> simp only [eq] <;> rfl

def bodyWidth (b n m : ℕ) :=
  let w := fieldWidth b n m
  spanBits (w+w) m + (spanBits 1 m + spanBits w (b+m))

/-- No validity hypothesis on either of the masks or the tail.
The split in the proof is not an input to the two draws. -/
theorem ports (b n m : ℕ) (x : Bus (rowWidth b n m)) :
    let p := (Canon.layout b n m).parse x
    let h : Cursor := ⟨[],List.ofFn x⟩
    List.ofFn (draw b h).1 = maskBits p.1 ∧
      List.ofFn (draw b (draw b h).2).1 = maskBits p.2.1 := by
  intro p h
  let a := spanBits 1 b
  let d := bodyWidth b n m
  have size : a = b := by simp only [a,spanBits_eq,mul_one]
  have one : List.ofFn (draw b h).1 = List.ofFn (draw a h).1 := by rw [size]
  have two : List.ofFn (draw b (draw b h).2).1 =
      List.ofFn (draw a (draw a h).2).1 := by rw [size]
  have all : (draw (a+(a+d)) h).1 = x := full_draw x
  have left : front a (a+d) x = (draw a h).1 := by
    have e := congrArg (front a (a+d)) all
    rw [split_draw a (a+d) h,front_concat] at e
    exact e.symm
  have right : front a d (back a (a+d) x) = (draw a (draw a h).2).1 := by
    have e := congrArg (back a (a+d)) all
    rw [split_draw a (a+d) h,back_concat] at e
    rw [← e,split_draw a d,front_concat]
  change _ = maskBits (((raw 1).vector b).parse (front a (a+d) x)) ∧
    _ = maskBits (((raw 1).vector b).parse (front a d (back a (a+d) x)))
  rw [one,two,mask_parse,mask_parse,left,right] <;> exact ⟨rfl,rfl⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.mask_record
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.mask_parse
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.full_draw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.ports
