import URMCodeStream

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open Sequential (emit emit_spec)
variable {d h : ℕ}

/-- This index occurs only in the termination proof. It counts the
pulses up to the first carry, starting from an arbitrary phase. -/
def stopsIn (top : Bus d) : ℕ → Phase d → Prop
  | 0, s => s.1 = true
  | n+1, s => s.1 = false ∧ stopsIn top n (roll top s.2).value

abbrev Finishes (top : Bus d) (s : Phase d) := ∃ n, stopsIn top n s

theorem stops_pulses (top : Bus d) (xs : Strip d) (rs : List (Strip d))
    (s : Phase d) (tr : Pulses top rs s (true,xs)) :
    stopsIn top rs.length s := by
  induction rs generalizing s with
  | nil =>
    change s = (true,xs) at tr
    subst s
    rfl
  | cons x rs ih =>
    rw [Pulses] at tr
    rw [tr.1,List.length_cons,stopsIn]
    exact ⟨rfl,ih _ tr.2⟩

section
variable {top : Bus d} {s : Phase d}

theorem finishes_roll (ok : Finishes top s) (go : s.1 ≠ true) :
    Finishes top (roll top s.2).value := by
  obtain ⟨n,hn⟩ := ok
  cases n with
  | zero => exact (go hn).elim
  | succ n =>
    rw [stopsIn] at hn
    exact ⟨n,hn.2⟩

noncomputable def remaining (ok : Finishes top s) : ℕ := by
  classical
  exact Nat.find ok

theorem remaining_roll (ok : Finishes top s) (go : s.1 ≠ true) :
    remaining (finishes_roll ok go) < remaining ok := by
  classical
  have stop : stopsIn top (remaining ok) s := Nat.find_spec ok
  cases e : remaining ok with
  | zero =>
    rw [e,stopsIn] at stop
    exact (go stop).elim
  | succ n =>
    rw [e,stopsIn] at stop
    exact Nat.lt_succ_of_le (Nat.find_min' (finishes_roll ok go) stop.2)

end

structure Written where
  bits : List Bool
  gates : ℕ
  writes : ℕ
  control : ℕ

/-- The phase flag controls both termination and the stream marker.
The measure is erased. No output count drives a reader. -/
def writePhase (top : Bus d) (s : Phase d) (ok : Finishes top s) : Written :=
  if go : s.1 = true then ⟨[false],0,1,1⟩
  else
    let z := roll top s.2
    let t := writePhase top z.value (finishes_roll ok go)
    let w := emit t.bits (true :: payload s.2)
    ⟨w.1,t.gates+z.gates,t.writes+w.2,t.control+1⟩
termination_by remaining ok
decreasing_by exact remaining_roll ok go

theorem writePhase_spec (top : Bus d) (xs : Strip d) (rs : List (Strip d))
    (s : Phase d) (tr : Pulses top rs s (true,xs))
    (width : ∀ r ∈ rs, r.length = h) (ok : Finishes top s) :
    writePhase top s ok =
      ⟨marked rs,rs.length*(h*(10*d+6)),(marked rs).length,rs.length+1⟩ := by
  induction rs generalizing s with
  | nil =>
    change s = (true,xs) at tr
    subst s
    rw [writePhase]
    simp [marked]
  | cons r rs ih =>
    rw [Pulses] at tr
    obtain ⟨rfl,tail⟩ := tr
    have more := ih _ tail (fun y hy => width y (List.mem_cons_of_mem r hy))
      (finishes_roll ok (by decide : false ≠ true))
    rw [writePhase,dif_neg (by decide : false ≠ true)]
    simp only [more,emit_spec,roll_gates,width r (by simp),marked,List.cons_append,
      List.length_cons,List.length_append,Nat.succ_mul]
    congr 1 <;> omega

def writeMask (d : ℕ) (mask : List Bool)
    (ok : Finishes (pinTotal d mask).value (false,resetStrip d mask)) : Written :=
  let p := pinTotal d mask
  let t := writePhase p.value (false,resetStrip d mask) ok
  ⟨t.bits,p.gates+t.gates,t.writes,t.control⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.stops_pulses
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.finishes_roll
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.remaining_roll
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.writePhase_spec
