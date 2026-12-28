import URMMillSegment

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)

/-- Empty the two scratch tapes together. The first input
clocks the second, including the failed test at the end. -/
theorem back_path (bs xs zs us vs : List Bool) (len : us.length = vs.length) :
    Segment .back ⟨[],bs,xs,zs,us,vs⟩ (us.length+1) (10*us.length+1)
      .pick ⟨[],bs,us.reverse ++ xs,vs.reverse ++ zs,[],[]⟩ := by
  induction us generalizing xs zs vs with
  | nil =>
    cases vs with
    | nil => exact single fun f => ⟨f,rfl⟩
    | cons => simp at len
  | cons x us ih =>
    cases vs with
    | nil => simp at len
    | cons z vs =>
      have h : Segment .back ⟨[],bs,xs,zs,x::us,z::vs⟩ 1 10
          .back ⟨[],bs,x::xs,z::zs,us,vs⟩ :=
        single fun f => ⟨{f with saved := x::f.saved, out := z::f.out,
          base := f.base.tail, acc := f.acc.tail},rfl⟩
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
      exact (h.join (ih (x::xs) (z::zs) vs (Nat.succ.inj len))).count (by omega) (by omega)

variable {d : ℕ}

def ready (bs : List Bool) (x z : Bus d) : Words :=
  ⟨[],bs,List.ofFn x,List.ofFn z,[],[]⟩

def held (bs : List Bool) (x z : Bus d) : Words :=
  ⟨[],bs,[],[],(List.ofFn x).reverse,(List.ofFn z).reverse⟩

theorem restore_path (bs : List Bool) (x z : Bus d) :
    Segment .back (held bs x z) (d+1) (10*d+1) .pick (ready bs x z) := by
  simpa only [held,ready,List.length_reverse,List.length_ofFn,List.reverse_reverse,
    List.append_nil] using back_path bs [] [] (List.ofFn x).reverse (List.ofFn z).reverse
      (by simp only [List.length_reverse,List.length_ofFn])

theorem seed_path (bs : List Bool) (x : Bus d) (us vs : List Bool) :
    Segment .seed ⟨[],bs,List.ofFn x,[],us,vs⟩ (d+1) (7*d+1)
      .back ⟨[],bs,[],[],(List.ofFn x).reverse ++ us,(List.ofFn (zero d)).reverse ++ vs⟩ := by
  induction d generalizing us vs with
  | zero =>
    simp only [List.ofFn_zero,List.reverse_nil,List.nil_append,mul_zero,zero_add]
    exact single fun f => ⟨f,rfl⟩
  | succ d ih =>
    let t := fun i : Fin d => x i.succ
    have h : Segment .seed ⟨[],bs,x 0::List.ofFn t,[],us,vs⟩ 1 7
        .seed ⟨[],bs,List.ofFn t,[],x 0::us,false::vs⟩ :=
      single fun f => ⟨{f with base := x 0::f.base, saved := f.saved.tail,
        out := f.out.tail},rfl⟩
    simp only [List.ofFn_succ,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (h.join (ih t (x 0::us) (false::vs))).count (by omega) (by omega)

theorem start_path (bs : List Bool) (x : Bus d) :
    Segment .seed ⟨[],bs,List.ofFn x,[],[],[]⟩ (2*d+2) (17*d+2)
      .pick (ready bs x (zero d)) := by
  have h := seed_path bs x [] []
  simp only [List.append_nil] at h
  exact (h.join (restore_path bs x (zero d))).count (by omega) (by omega)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.back_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.restore_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.seed_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.start_path
