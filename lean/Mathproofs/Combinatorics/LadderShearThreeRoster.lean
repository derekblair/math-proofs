import Mathproofs.Combinatorics.LadderShearThree0Direct
import Mathproofs.Combinatorics.LadderShearThree0Uniform
import Mathproofs.Combinatorics.LadderShearThree1Direct
import Mathproofs.Combinatorics.LadderShearThree2Direct
import Mathproofs.Combinatorics.LadderShearThree3Direct
import Mathproofs.Combinatorics.LadderShearThree3Uniform
import Mathproofs.Combinatorics.LadderShearThree4Direct
import Mathproofs.Combinatorics.LadderShearThree4Uniform
import Mathproofs.Combinatorics.LadderShearThree5Direct
import Mathproofs.Combinatorics.LadderShearThree5Uniform

namespace Mathproofs.LadderShearThreeRoster
open Mathproofs.LadderShearThreeReplay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def needed (h m t : Nat) (s : Int) : Bool :=
  if h == 0 || h == 1 || h == 2 then m == 0 || t == 0
  else if h == 3 then m == 0
  else if h == 4 then t == 0 && s == 0
  else m == 0 && t == 0

def classes : List (Int × Int) := [(3,0),(9,0),(9,1),(9,2),(27,0)]

def expected : List Slot :=
  (List.range 6).flatMap fun h =>
    (List.range 2).flatMap fun m =>
      (List.range 2).flatMap fun t =>
        (if m == 0 then ([0,1,2] : List Int) else [0]).flatMap fun s =>
          if needed h m t s then classes.map (fun (n,c) => (h,m,t,s,n,c)) else []

def actual : List Slot :=
  Mathproofs.LadderShearThree0Direct.slots ++
  Mathproofs.LadderShearThree0Uniform.slots ++
  Mathproofs.LadderShearThree1Direct.slots ++
  Mathproofs.LadderShearThree2Direct.slots ++
  Mathproofs.LadderShearThree3Direct.slots ++
  Mathproofs.LadderShearThree3Uniform.slots ++
  Mathproofs.LadderShearThree4Direct.slots ++
  Mathproofs.LadderShearThree4Uniform.slots ++
  Mathproofs.LadderShearThree5Direct.slots ++
  Mathproofs.LadderShearThree5Uniform.slots

theorem all_slots_present :
    actual.length = 160 ∧ expected.length = 160 ∧ actual.Nodup ∧
      expected.all actual.contains = true := by decide

#print axioms all_slots_present

end Mathproofs.LadderShearThreeRoster
