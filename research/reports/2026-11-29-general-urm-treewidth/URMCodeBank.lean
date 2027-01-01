import URMCodeSweep

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open Sequential (Readout emit emit_spec pull_spec)
variable {d : ℕ}

/-- Fixed order within the counter bank. The enables are stored even
for blanks and the leading word is shared by the whole strip. -/
def stripBits : Strip d → List Bool
  | [] => []
  | x::xs => x.1 :: (List.ofFn x.2 ++ stripBits xs)

def readStrip (d : ℕ) : ℕ → List Bool → Readout (Strip d)
  | 0, s => ⟨[],s,0⟩
  | h+1, s =>
    let w := Sequential.pull d s.tail
    let t := readStrip d h w.rest
    ⟨(s.headD false,w.value)::t.value,t.rest,t.reads+w.reads+1⟩

theorem stripBits_length (xs : Strip d) :
    (stripBits xs).length = xs.length*(d+1) := by
  induction xs with
  | nil => simp [stripBits]
  | cons x xs ih =>
    simp only [stripBits,List.length_cons,List.length_append,List.length_ofFn,ih,Nat.succ_mul]
    omega

theorem readStrip_eq (xs : Strip d) (tail : List Bool) :
    readStrip d xs.length (stripBits xs ++ tail) = ⟨xs,tail,xs.length*(d+1)⟩ := by
  induction xs with
  | nil => simp [stripBits,readStrip]
  | cons x xs ih =>
    simp only [List.length_cons,stripBits,List.cons_append,List.append_assoc,readStrip,
      List.tail_cons,List.headD,pull_spec,ih,Prod.mk.eta,Nat.succ_mul,Nat.add_assoc]

abbrev Bank (d : ℕ) := Bus d × Phase d

def bankWidth (h d : ℕ) := d+1+h*(d+1)

def bankBits (v : Bank d) :=
  List.ofFn v.1 ++ (v.2.1 :: stripBits v.2.2)

def readBank (h d : ℕ) (s : List Bool) : Readout (Bank d) :=
  let p := Sequential.pull d s
  let t := readStrip d h p.rest.tail
  ⟨(p.value,p.rest.headD false,t.value),t.rest,p.reads+1+t.reads⟩

theorem bankBits_length (v : Bank d) :
    (bankBits v).length = bankWidth v.2.2.length d := by
  simp only [bankBits,List.length_append,List.length_ofFn,List.length_cons,stripBits_length,
    bankWidth]
  omega

theorem readBank_eq (v : Bank d) (tail : List Bool) :
    readBank v.2.2.length d (bankBits v ++ tail) = ⟨v,tail,bankWidth v.2.2.length d⟩ := by
  simp only [readBank,bankBits,List.append_assoc,pull_spec,List.cons_append,List.tail_cons,
    List.headD,readStrip_eq,Prod.mk.eta,bankWidth]

/-- The decoder uses the layout width. No length pass over the strip
or the bits is part of the transfer. -/
def reload (h : ℕ) (v : Bank d) : Tally (Bank d) :=
  let w := emit [] (bankBits v)
  let r := readBank h d w.1
  ⟨r.value,0,w.2+r.reads,0⟩

theorem reload_eq (h : ℕ) (v : Bank d) (size : v.2.2.length = h) :
    reload h v = ⟨v,0,2*bankWidth h d,0⟩ := by
  subst h
  simp only [reload,emit_spec,readBank_eq,bankBits_length,two_mul]

theorem roll_length (top : Bus d) (xs : Strip d) :
    (roll top xs).value.2.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [roll,List.length_cons,ih]

/-- The terminal bank is transferred too. -/
def bankTraffic (h d n : ℕ) := (n+1)*(2*bankWidth h d)

theorem bankTraffic_succ (h d n : ℕ) :
    bankTraffic h d (n+1) = bankTraffic h d n + 2*bankWidth h d :=
  Nat.succ_mul _ _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.stripBits_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.readStrip_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.bankBits_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.readBank_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.reload_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.roll_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.bankTraffic_succ
