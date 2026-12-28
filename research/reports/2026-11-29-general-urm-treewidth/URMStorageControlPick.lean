import URMRelaySelect

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

/-- Only the halt arm is reachable on return. -/
def readHalt : Node → ℕ → Capture
  | .halt _ l s w dst, p => ⟨if l then some dst.live else none,⟨s,w,p⟩,dst⟩
  | .next _ _ s w, p | .reading _ _ _ s w, p | .rewind _ _ s w, p
  | .output _ _ s w _, p => ⟨none,⟨s,w,p⟩,⟨[],[]⟩⟩

def stepped (xs f : List Bool) (v : Pack) : Capture :=
  (Relay.selectRows xs f v).1

/-- Equality includes all free sides, both swapped timer roles
and the new cumulative meter, on arbitrary initial data. -/
theorem stepped_eq (xs f : List Bool) (v : Pack) :
    stepped xs f v = capture xs f v := by
  exact (Relay.selectRows_eq xs f v).1

theorem stepped_spec {v : Pack} {d j : ℕ} {s : List Bool}
    (ok : linked v d ⟨[],s⟩ []) (a : Bus j) :
    let z := stepped (List.ofFn a) [] v
    z.hit = (gather (List.ofFn a) (marks d) ⟨[],s⟩ none 0).hit ∧
      linked z.data d ⟨[],s⟩ [] ∧
      z.data.work ≤ v.work+j*(32*d+9)+3 ∧
      size z.data ≤ size v+7*(j*d) := by
  simp only [stepped_eq]
  exact reuse_pick ok a

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.stepped_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.stepped_spec
