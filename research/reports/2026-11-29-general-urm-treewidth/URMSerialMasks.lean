import URMSerialZip

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open Routing
variable {m : ℕ}

structure Pending (m : ℕ) where
  required : Bus m
  allowed : Bus m
  yes : List Bool
  no : List Bool
  oldQ : List Bool
  oldD : List Bool
  patchGates : ℕ
  extra : ℕ

/-- Three copies of q and two each of the marker, d and the
cleared mask. The trial can consume both of its words immediately. -/
def prepare (a q d : Bus m) : Pending m :=
  let x := emit [] (List.ofFn a)
  let y := emit [] (List.ofFn q)
  let z := emit [] (List.ofFn d)
  let i := duplicate x.1
  let j := duplicate y.1
  let k := duplicate z.1
  let h := duplicate j.kept
  let u := zipPass (fun b v => v || b) 1 i.kept j.made
  let v := zipPass (fun b w => w && !b) 2 i.made k.made
  let w := duplicate v.bits
  let l := outputWord m h.made
  let r := outputWord m w.made
  ⟨l.1,r.1,u.bits,w.kept,h.kept,k.kept,u.gates+v.gates,
    2*x.2+2*y.2+2*z.2+i.extra+j.extra+k.extra+h.extra+u.extra+v.extra+w.extra+l.2+r.2⟩

theorem prepare_eq (a q d : Bus m) :
    prepare a q d =
      ⟨q,Pulse.clearAt a d,List.ofFn (Pulse.setAt a q),List.ofFn (Pulse.clearAt a d),
        List.ofFn q,List.ofFn d,3*m,124*m+19⟩ := by
  simp only [prepare,emit_spec,List.append_nil,List.length_ofFn,duplicate_eq,
    zipPass_eq,outputWord_eq,Pulse.setAt,Pulse.clearAt,forkFee,passFee]
  congr 1 <;> omega

def commit (u : Pending m) (take : Bool) : Output (Bus m × Bus m) × ℕ :=
  let l := choose take u.yes u.oldQ
  let r := choose take u.oldD u.no
  let x := outputWord m l.bits
  let y := outputWord m r.bits
  (⟨(x.1,y.1),l.gates+r.gates⟩,l.extra+r.extra+x.2+y.2)

theorem commit_eq (a q d : Bus m) (take : Bool) :
    commit (prepare a q d) take =
      (Pulse.update a take q d (Pulse.clearAt a d),28*m+4) := by
  rw [prepare_eq]
  simp only [commit,choose_eq,outputWord_eq,Pulse.update,passFee,selectBus]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.prepare_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.commit_eq
