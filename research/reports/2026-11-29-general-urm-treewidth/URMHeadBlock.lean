import URMHeadPlug

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
open Routing
variable {n m j : ℕ}

def blockFee (n m j : ℕ) :=
  pinFee n m j + pinFee n m j + sockets n m + (18*cellBits n m+4) + (18*cellBits n m+4)

/-- The second pin and the skip pass use the tapes actually returned
by the earlier passes. The two opcode switches are serial as well. -/
def issue (b s : List Bool) (w : Block n m j) : Access n m :=
  let x := readPin b s w.left
  let y := readPin x.bank x.stack w.right
  let p := product x.scan.out.value y.scan.out.value
  let q := compete x.scan.out.value y.scan.out.value
  let u := run w.alt q.value p.value
  let v := readSkip y.bank w.left
  let z := run w.skip v.scan.out.value u.1.value
  ⟨⟨⟨z.1.value,x.scan.out.gates+y.scan.out.gates+p.gates+q.gates+u.1.gates+
      v.scan.out.gates+z.1.gates⟩,x.scan.reads+y.scan.reads+v.scan.reads⟩,
    v.home,y.stack,x.extra+y.extra+v.extra+u.2+z.2⟩

theorem issue_eq (b s : List Bool) (w : Block n m j) :
    issue b s w = ⟨issueBlock b s w,b,s,blockFee n m j⟩ := by
  simp only [issue,readPin_eq,readSkip_eq,run_eq,issueBlock,blockFee]

theorem block_paid (b s : List Bool) (w : Block n m j) :
    blockFee n m j ≤ 12*(issueBlock b s w).reads + 8*(issueBlock b s w).out.gates := by
  have x := pin_paid b s w.left
  have y := pin_paid b s w.right
  have v := skip_paid b w.left
  have mux : 18*cellBits n m+4 ≤ 8*muxPrice n m := by
    unfold muxPrice cellBits
    omega
  simp only [blockFee,issueBlock,blend_gates]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.issue_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.block_paid
