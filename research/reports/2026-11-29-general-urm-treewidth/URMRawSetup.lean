import URMRawUp

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
variable {m : ℕ}

structure Screen where
  force : List Bool
  info : Sizes
  check : Guard
  work : ℕ

/-- The input consists of a unary precision word, a guarded
bank and a force tape. Lengths below are ledger entries only. -/
def screenBits (bs input force : List Bool) : Screen :=
  let b := measure force
  let c := scoreMarks bs b.made
  let d := expand c.first c.second
  let e := measure input
  let f := cancel d.bank e.made [] 0
  let u := checkGuard f.first e.kept false 0
  let p := 4*b.kept.length+b.extra+c.cost+d.work+e.extra+f.cost+(5*u.reads+1)
  ⟨b.kept,{d with bank := f.second},u,p⟩

theorem screenBits_eq (B g : ℕ) (input : List Bool) (q : Bus m)
    (len : input.length = g+bankSize (Nat.log 2 m+1+B) m) :
    screenBits (marks B) input (List.ofFn q) =
      let n := Nat.log 2 m+1+B
      let h := HeadTape.screen g input false
      Screen.mk (List.ofFn q) (sizes n m) ⟨h.1,h.2,g⟩ (setup B n m g) := by
  have c := cancel_eq (bankSize (Nat.log 2 m+1+B) m) g 0 0
  rw [zero_add] at c
  change cancel _ _ [] 0 = _ at c
  simp only [screenBits,measure_eq,List.length_ofFn,score_eq,expand_eq,sizes,
    len,c,guard_eq,zero_add,setup]

structure Boot where
  answer : List Bool
  next : Context

/-- Keep the complete initial answer when extracting the target
score. The resulting tapes are the actual inputs to the walk. -/
def boot (u : Sizes) (t b k : List Bool) (p : ℕ) : Boot :=
  let x := Extent.recover u.exponent u.recoverEdges t
  let y := playBits ⟨u.cell,u.edges,u.socket,x.steps⟩ x.code b
  let l := duplicate y.bits
  let j := duplicate y.next.socket
  let w := parts j.made l.made
  let s : Supply := ⟨renewSocket y.next j.kept,u.bank,y.code,y.bank,p+allowance y⟩
  ⟨l.kept,⟨w.key,k,s⟩⟩

theorem boot_eq {n r : ℕ} (t b : List Bool) (k : Bus (m+1)) (p : ℕ)
    (len : t.length = tapeBits n m r) :
    boot (sizes n m) t b (List.ofFn k) p =
      let y := (evaluate n m r t b).out.value
      Boot.mk (record (cellLayout n m) y)
        (context y.data.objective k r t b (p+reserve n m r)) := by
  have u : Kit.mk (marks (cellBits n m)) (marks m) (marks (2+(n+1))) (marks r) =
      kit n m r := rfl
  simp only [boot,sizes,Extent.recover_eq t len,u]
  rw [allowance_eq]
  simp only [playBits_eq,output_eq,duplicate_eq,socket_eq,renew_eq,parts_eq,
    splitCell,context,ready]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.screenBits_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.boot_eq
