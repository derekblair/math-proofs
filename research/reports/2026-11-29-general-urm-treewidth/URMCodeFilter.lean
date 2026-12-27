import URMCodePacket

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open Sequential (emit emit_spec)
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
def screen {n d : ℕ} (gate : (Fin n → Bus d) → Output Bool) : List Bool → Screened
  | [] => ⟨[false],[],0,0,1,0⟩
  | false::s => ⟨[false],s,0,1,1,1⟩
  | true::s =>
    let h := takeWords n d s
    let z := gate h.value
    let t := screen gate h.rest
    let w := if z.value then emit t.bits (true :: h.bits) else (t.bits,0)
    ⟨w.1,t.rest,t.gates+z.gates,t.reads+h.reads+1,t.writes+w.2,t.control+2⟩
termination_by s => s.length
decreasing_by exact takeWords_shorter n d s

variable {b q d : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Fin b → Bool) (f : Fin q ≃ E) (gate : (Fin (b+q) → Bus d) → Output Bool)

/-- The filter works on arbitrary sequences, with repetitions allowed.
The trailing string is outside the cost and survives untouched. -/
theorem screen_eq (cs : List (Code (Pins a E))) (s : List Bool) :
    let ys := cs.filter (fun c => (gate (fields a f d c)).value)
    screen gate (framed a f d cs ++ s) =
      ⟨framed a f d ys,s,(cs.map (fun c => (gate (fields a f d c)).gates)).sum,
        streamSize (b+q) d cs.length,streamSize (b+q) d ys.length,2*cs.length+1⟩ := by
  induction cs with
  | nil =>
    simp only [framed,List.map_nil,marked,List.cons_append,List.nil_append,List.filter_nil]
    rw [screen]
    simp [streamSize]
  | cons c cs ih =>
    rw [framed_cons,List.cons_append,List.append_assoc,screen]
    cases e : (gate (fields a f d c)).value <;>
      simp only [takeWords_eq,ih,e,List.filter_cons,Bool.false_eq_true,if_false,if_true,
        List.map_cons,List.sum_cons,List.length_cons,framed_cons,emit_spec,List.cons_append,
        payload_length,streamSize_succ,Nat.add_zero] <;>
      congr 1 <;> omega

theorem test_sum {I : Type} (test : I → Output Bool) (cs : List I) (k : ℕ)
    (cost : ∀ c, (test c).gates = k) :
    (cs.map (fun c => (test c).gates)).sum = cs.length*k := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons,List.sum_cons,ih,cost,List.length_cons,Nat.succ_mul,add_comm]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.screen_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.test_sum
