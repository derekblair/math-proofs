import URMSerialFork

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
structure SumTape where
  bits : List Bool
  carry : Bool
  gates : ℕ
  extra : ℕ

/-- One end test on equal extents, two pops and one push.
The two local input maps cost a total of w gates per position. -/
def scan (f g : Bool → Bool) (w : ℕ) :
    List Bool → List Bool → List Bool → Bool → ℕ → ℕ → SumTape
  | x::xs, y::ys, s, c, h, p =>
    let z := cell (f x) (g y) c
    scan f g w xs ys (z.value.1::s) z.value.2 (h+w+z.gates) (p+7)
  | _, _, s, c, h, p => ⟨s,c,h,p+1⟩

theorem scan_eq (f g : Bool → Bool) (w : ℕ) {d : ℕ} (x y : Bus d)
    (s : List Bool) (c : Bool) (h p : ℕ) :
    let z := ripple d (fun i => f (x i)) (fun i => g (y i)) c
    scan f g w (List.ofFn x) (List.ofFn y) s c h p =
      ⟨(List.ofFn z.value.1).reverse ++ s,z.value.2,h+(w+5)*d,p+7*d+1⟩ := by
  induction d generalizing s c h p with
  | zero => simp only [List.ofFn_zero,scan,List.reverse_nil,List.nil_append,ripple,
      mul_zero,add_zero]
  | succ d ih =>
    simp only [List.ofFn_succ,scan,ripple,Fin.cases_zero,Fin.cases_succ,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [ih]
    simp only [cell,Nat.mul_succ]
    congr 1 <;> omega

def sumPass (f g : Bool → Bool) (w : ℕ) (x y : List Bool) (c : Bool) : SumTape :=
  let z := scan f g w x y [] c 0 0
  let r := HeadTape.restore z.bits [] z.extra
  ⟨r.1,z.carry,z.gates,r.2⟩

def passFee (d : ℕ) := 12*d+2

theorem sumPass_eq (f g : Bool → Bool) (w : ℕ) {d : ℕ} (x y : Bus d) (c : Bool) :
    let z := ripple d (fun i => f (x i)) (fun i => g (y i)) c
    sumPass f g w (List.ofFn x) (List.ofFn y) c =
      ⟨List.ofFn z.value.1,z.value.2,(w+5)*d,passFee d⟩ := by
  simp only [sumPass,scan_eq,HeadTape.restore_eq,List.append_nil,List.reverse_reverse,
    List.length_reverse,List.length_ofFn,zero_add,passFee]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.scan_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.sumPass_eq
