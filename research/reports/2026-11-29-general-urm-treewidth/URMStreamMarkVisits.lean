import URMStreamMarkGroups
import URMTableChildVisits

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames
open Linker Linker.Producer TableTape
variable {b k : ℕ}

/-- Each node contributes two stops. Each emission contributes
a payload and an action mark. Each child row occurrence contributes
a parent mark and an inner stop, even for an empty action group. -/
theorem description_headers (n m : ℕ) (o : Outline b k) :
    headers (description n m o) =
      2 * (total (fun _ => 1) (openTree o) +
        total (fun t => (rawStates m t).length) (openTree o) +
        total (Child.scans m List.length) (openTree o)) := by
  induction o with
  | leaf => rfl
  | add x c ih =>
    simp only [description,headers,ih,add_headers,← raw_payloads,List.length_map,
      openTree,total,Child.scans]
    omega
  | drop x c ih =>
    simp only [description,headers,ih,drop_headers,← raw_payloads,List.length_map,
      openTree,total,Child.scans]
    omega
  | edge x y p c ih =>
    simp only [description,headers,ih,edge_headers,← raw_payloads,List.length_map,
      openTree,total,Child.scans]
    omega
  | join l r il ir =>
    simp only [description,headers,il,ir,join_headers,← raw_payloads,List.length_map,
      openTree,total,Child.scans]
    omega

/-- Charge the stack traffic against scans and visits on the whole
tree. The node term also covers stops where no proposals are tried. -/
theorem header_traffic (n m : ℕ) (o : Outline b k) :
    2*headers (description n m o) ≤
      4*total (fun _ => 1) (openTree o) +
      12*total (localVisits (base m : Word m)) (openTree o) := by
  rw [description_headers]
  have raw := Child.total_le (fun t : Tree b => (rawStates m t).length)
    (localVisits (base m : Word m)) (Raw.emissions_visits m) (openTree o)
  have scans := Child.scans_visits m (openTree o)
  omega

/-- One head step for every read or write of a header bit. -/
theorem header_motion (n m : ℕ) (o : Outline b k) :
    4*headers (description n m o) ≤
      8*total (fun _ => 1) (openTree o) +
      24*total (localVisits (base m : Word m)) (openTree o) := by
  have h := header_traffic n m o
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.description_headers
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.header_traffic
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Frames.header_motion
