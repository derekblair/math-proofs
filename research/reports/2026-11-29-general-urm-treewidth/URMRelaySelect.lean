import URMRelayRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

/-- Return a capture and the number of elementary actions. The
second arm is unreachable from a selector start. -/
def selectRows (xs f : List Bool) (v : Pack) : Capture × ℕ :=
  let z := run (entry (beginPick xs f v)) v.work 0
  match z.1 with
  | .halt _ l s w t => (⟨if l then some t.live else none,⟨s,w,z.2.1⟩,t⟩,z.2.2)
  | _ => (⟨none,v,⟨[],[]⟩⟩,z.2.2)

theorem selectRows_eq (xs f : List Bool) (v : Pack) :
    (selectRows xs f v).1 = capture xs f v ∧
      v.work+(selectRows xs f v).2 ≤ (capture xs f v).data.work := by
  obtain ⟨j,e,b⟩ := run_pick xs f v
  rw [selectRows,e]
  exact ⟨rfl,b⟩

theorem select_bound {v : Pack} {d j : ℕ} {s : List Bool}
    (ok : linked v d ⟨[],s⟩ []) (a : Bus j) :
    (selectRows (List.ofFn a) [] v).2 ≤ j*(32*d+9)+3 := by
  have h := (selectRows_eq (List.ofFn a) [] v).2
  have g := (reuse_pick ok a).2.2.1
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.selectRows_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Relay.select_bound
