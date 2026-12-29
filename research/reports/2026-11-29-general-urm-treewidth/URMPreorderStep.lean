import URMPreorderBits

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder
open Forest.Stream.Returns (Head)

/-- Only the current bank survives between node visits. The
pending right siblings live on the saved tape, one bank apiece. -/
structure Cursor (b d : ℕ) where
  bank : Option (Bank b d)
  input : Head
  out : List Bool
  saved : Head
  cost : ℕ

variable {b d : ℕ}

def resume (b d : ℕ) (h : Head) (dst : List Bool) (s : Head) (p : ℕ) : Cursor b d :=
  if s.live = [] then ⟨none,h,dst,s,p⟩
  else
    let z := restore b d s
    ⟨some z.1,h,dst,z.2.1,p+z.2.2⟩

theorem resume_frame (r : Bank (b+1) d) (h : Head) (dst s g : List Bool) (p : ℕ) :
    resume (b+1) d h dst ⟨(image r).reverse ++ s,g⟩ p =
      ⟨some r,h,dst,⟨s,image r ++ g⟩,p+3*width (b+1) d⟩ := by
  have ne : (image r).reverse ++ s ≠ [] := by
    intro e
    have hlen := congrArg List.length e
    simp only [List.length_append,List.length_reverse,image_length,width,
      Routing.spanBits,List.length_nil] at hlen
    omega
  simp only [resume,if_neg ne,restore_eq]

/-- Charge two per input pop and two per output push, plus one
grouped dispatch per header. Gate evaluation is still a circuit
operation. A leaf alone tests whether another bank is waiting. -/
def step : Cursor b d → Cursor b d
  | ⟨some _,⟨false::false::xs,f⟩,dst,s,p⟩ =>
    resume b d ⟨xs,false::false::f⟩ (false::false::dst) s (p+9)
  | ⟨some r,⟨false::true::xs,f⟩,dst,s,p⟩ =>
    let z := save r s
    ⟨some r,⟨xs,true::false::f⟩,true::false::dst,z.1,p+9+z.2⟩
  | ⟨some r,⟨true::false::drop::xs,f⟩,dst,s,p⟩ =>
    let x := name d ⟨xs,drop::false::true::f⟩
    let i := if drop then seek (unused r) else seek (matchesWord r x.1)
    let u := storeWord r i.value (if drop then (true,x.1) else (false,zero d))
    let a := address b i.value (drop::false::true::dst)
    ⟨some u.value,x.2,a.1,s,p+13+2*d+i.gates+u.gates+a.2⟩
  | ⟨some r,⟨true::true::xs,f⟩,dst,s,p⟩ =>
    let x := name d ⟨xs,true::true::f⟩
    let y := name d x.2
    let i := seek (matchesWord r x.1)
    let j := seek (matchesWord r y.1)
    let a := address b i.value (true::true::dst)
    let z := address b j.value a.1
    let u := send (List.ofFn x.1) z.1
    let v := send (List.ofFn y.1) u.1
    ⟨some r,y.2,v.1,s,p+9+4*d+i.gates+j.gates+a.2+z.2+u.2+v.2⟩
  | x => x

/-- External observation count. The dispatch itself consults
neither a tree, a depth counter nor the charge. -/
def run : ℕ → Cursor b d → Cursor b d
  | 0, x => x
  | i+1, x => run i (step x)

theorem run_add (i j : ℕ) (v : Cursor b d) : run (i+j) v = run j (run i v) := by
  induction i generalizing v with
  | zero => simp only [zero_add,run]
  | succ i ih => rw [Nat.succ_add]; exact ih (step v)

theorem stopped (h s : Head) (dst : List Bool) (p i : ℕ) :
    run i (⟨none,h,dst,s,p⟩ : Cursor b d) = ⟨none,h,dst,s,p⟩ := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.resume_frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.run_add
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.stopped
