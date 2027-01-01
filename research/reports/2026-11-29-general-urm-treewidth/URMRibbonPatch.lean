import URMRibbonRelay

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Memory.Frame (marks)
open Routing

structure Patched where
  bits : List Bool
  original : List Bool
  socket : List Bool
  timer : List Bool
  reads : ℕ
  gates : ℕ

/-- The two masks drive flag changes. The renewed socket timer
moves score bits verbatim. No bank of typed sockets is built. -/
def patch {m : ℕ} (socket timer bank : List Bool) (q d : Bus m) : Patched :=
  let x := takeField timer ⟨[],bank⟩
  let f := emit [] (List.ofFn q)
  let g := emit [] (List.ofFn d)
  let a := updateBank f.1 g.1 socket ⟨x.bits,[],0,0⟩
  let y := HeadTape.restore a.1.saved [] a.1.work
  ⟨y.1,home x.head,a.2,x.timer,x.reads,a.1.gates⟩

theorem incoming (n m : ℕ) (b : List Bool) :
    takeField (marks (bankSize n m)) ⟨[],b⟩ =
      ⟨(HeadTape.draw (bankSize n m) ⟨[],b⟩).2,marks (bankSize n m),
      frames (socketLayout n) (fetch (bankLayout n m) b).value,bankSize n m⟩ := by
  have h : bankSize n m = spanBits (2+(n+1)) m := (spanBits_eq _ _).symm
  rw [field_eq,h]
  have v := port_value (bankLayout n m) ⟨[],b⟩
  change (bankLayout n m).parse _ = (fetch (bankLayout n m) b).value at v
  rw [← v,bank_bits]

theorem patch_eq {m : ℕ} (n : ℕ) (b : List Bool) (q d : Bus m) :
    patch (marks (2+(n+1))) (marks (bankSize n m)) b q d =
      let a := condition (fetch (bankLayout n m) b).value q d
      Patched.mk (frames (socketLayout n) a.value) b (marks (2+(n+1)))
        (marks (bankSize n m)) (bankSize n m) a.gates := by
  have h := sendAll_eq (fetch (bankLayout n m) b).value q d [] [] 0 0
  simp only [List.append_nil,zero_add] at h
  have back := (HeadTape.draw_spec (bankSize n m) ⟨[],b⟩).2.2.1
  simp only [patch,incoming,emit_spec,List.append_nil,update_eq,h,HeadTape.restore_eq,
    List.reverse_reverse,home_eq,back,condition] <;> rfl

theorem renew_le (n m : ℕ) :
    let h := bankSize n m
    17*h+2+2*h+(5*h+1)+(3*h+1)+5*h ≤ 64*(h+1) := by omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.incoming
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.patch_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.renew_le
