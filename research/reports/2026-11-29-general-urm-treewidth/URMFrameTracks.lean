import URMFrameCursor

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
theorem blank_push (n : ℕ) (a : List Bool) :
    List.replicate n false ++ false::a = false::(List.replicate n false ++ a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,List.cons_append,ih]

/-- The two command stacks grow in reverse order. Arbitrary
earlier commands and allocated cells may sit below them. -/
theorem drive_eq (xs : List Bool) (i : ℕ) (w r a : List Bool) (p : ℕ) :
    drive xs ⟨marks i,w,r,a,p⟩ =
      ⟨marks (i+xs.length),(track true i xs).reverse ++ w,
        (track false i xs).reverse ++ r,List.replicate xs.length false ++ a,
        p+9*ramp i xs.length+22*xs.length+1⟩ := by
  induction xs generalizing i w r a p with
  | nil => simp [drive,track,burst,encodeOps,ramp]
  | cons x xs ih =>
    have f := fan_eq x i 1 w r a p
    rw [add_comm 1 i] at f
    change fan x (marks i) ⟨[true],w,r,a,p⟩ = _ at f
    simp only [drive,f,ih,rev_track,List.append_assoc,List.cons_append,
      List.length_cons,List.replicate_succ,ramp,blank_push]
    rw [show i+1+xs.length = i+(xs.length+1) by omega,
      show p+9*i+22+9*ramp (i+1) xs.length+22*xs.length+1 =
        p+9*(i+ramp (i+1) xs.length)+22*(xs.length+1)+1 by omega]
    <;> rfl

def assemble (xs : List Bool) : Tracks :=
  let t := drive xs ⟨[],[],[],[],0⟩
  let r := HeadTape.restore t.reads [] t.cost
  let w := HeadTape.restore t.writes r.1 r.2
  ⟨t.cursor,w.1,[],t.blank,w.2⟩

theorem assemble_eq (xs : List Bool) :
    assemble xs = ⟨marks xs.length,encodeOps (schedule xs),[],
      List.replicate xs.length false,19*ramp 0 xs.length+52*xs.length+3⟩ := by
  have h := drive_eq xs 0 [] [] [] 0
  change drive xs ⟨[],[],[],[],0⟩ = _ at h
  simp only [assemble,h,List.append_nil,HeadTape.restore_eq,List.reverse_reverse,
    List.length_reverse,track_length,zero_add,schedule,code_append]
  unfold track
  congr 1 <;> omega

theorem storage (xs : List Bool) :
    (assemble xs).blank.length = xs.length ∧
    (schedule xs).length = 2*xs.length ∧
    (assemble xs).writes.length = 2*ramp 0 xs.length+6*xs.length := by
  obtain ⟨a,b⟩ := burst_size true 0 xs
  obtain ⟨c,d⟩ := burst_size false 0 xs
  simp only [assemble_eq,List.length_replicate,encoded_length,schedule,
    List.length_append,distance_append,a,b,c,d]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.blank_push
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.drive_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.assemble_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.storage
