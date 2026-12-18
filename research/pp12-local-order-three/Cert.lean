import Lean
namespace PP12OrderThree
def checkFixed (m f : Nat) : Bool :=
 let u := 12-3*m
 f > 0 && f % 3 == 2 && u % 2 == 0 &&
 (u == 0 || f == u-1) &&
 (m != 2 || f<=3) &&
 (m != 4 || 2*f<=18)
def possibilities :=
 (List.range 4 |>.map (·+1)).flatMap fun m =>
   ((List.range 12).filter (checkFixed m)).map fun f => (m,f)
theorem order_three_shapes : possibilities = [(4,2),(4,5),(4,8)] := by decide

def residual : List (Nat × Nat) := [(2,18),(5,12),(8,6)]
theorem free_edge_counts : residual.all (fun (f,e) => 22==2*f+e && e==6*((11-f)/3)) = true := by decide
#print axioms PP12OrderThree.order_three_shapes
#print axioms PP12OrderThree.free_edge_counts
end PP12OrderThree
