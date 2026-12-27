import URMCodePacket

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open Sequential (emit emit_spec)
variable {b q d : ℕ} {E : Type} [Fintype E]
    (a : Fin b → Bool) (f : Fin q ≃ E) (gate : Code (Pins a E) → Output Bool)

structure Screened where
  bits : List Bool
  rest : List Bool
  gates : ℕ
  reads : ℕ
  writes : ℕ
  control : ℕ

/-- Inspect one marker and one test bit per record. Emit the original
payload only on success. The terminating marker alone incurs one test.
On truncated input use the same padding convention as the bit reader. -/
def screen (d : ℕ) : List Bool → Screened
  | [] => ⟨[false],[],0,0,1,0⟩
  | false::s => ⟨[false],s,0,1,1,1⟩
  | true::s =>
    let h := packet a f d s
    let z := gate h.value
    let t := screen d h.rest
    let w := if z.value then emit t.bits (true :: h.bits) else (t.bits,0)
    ⟨w.1,t.rest,t.gates+z.gates,t.reads+h.reads+1,t.writes+w.2,t.control+2⟩
termination_by s => s.length
decreasing_by exact packet_shorter a f d s

variable [DecidableEq E]

/-- The filter works on arbitrary sequences, with repetitions allowed.
The trailing string is outside the cost and survives untouched. -/
theorem screen_eq (fit : Fintype.card (Pins a E) < 2^d)
    (cs : List (Code (Pins a E))) (s : List Bool) :
    let ys := cs.filter (fun c => (gate c).value)
    screen a f gate d (framed a f d cs ++ s) =
      ⟨framed a f d ys,s,(cs.map (fun c => (gate c).gates)).sum,
        streamSize (b+q) d cs.length,streamSize (b+q) d ys.length,2*cs.length+1⟩ := by
  induction cs with
  | nil =>
    simp only [framed,List.map_nil,marked,List.cons_append,List.nil_append,List.filter_nil]
    rw [screen]
    simp [streamSize]
  | cons c cs ih =>
    rw [framed_cons,List.cons_append,List.append_assoc,screen]
    cases e : (gate c).value <;>
      simp only [packet_eq a f fit,ih,e,List.filter_cons,Bool.false_eq_true,if_false,if_true,
        List.map_cons,List.sum_cons,List.length_cons,framed_cons,emit_spec,List.cons_append,
        payload_length,streamSize_succ,Nat.add_zero] <;>
      congr 1 <;> omega

theorem test_sum (cs : List (Code (Pins a E))) (k : ℕ) (cost : ∀ c, (gate c).gates = k) :
    (cs.map (fun c => (gate c).gates)).sum = cs.length*k := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,cost,ih,Nat.succ_mul,add_comm]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.screen_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.test_sum
