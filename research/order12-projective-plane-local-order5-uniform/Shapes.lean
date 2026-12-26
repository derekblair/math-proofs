import Lean
namespace PP12Shapes
def allowed (p : Nat) : List (Nat × Nat × Nat) :=
  (List.range (12/p)).flatMap fun n =>
    (List.range (11/p+1)).filterMap fun k =>
      let c := n+1
      let v := 12-p*c
      let f := 11-p*k
      if v%2=1 && f>0 then none
      else if v=2 && f>1 then none
      else some (c,v,f)

theorem order5 : allowed 5 = [(2,2,1)] := by decide
theorem order7 : allowed 7 = [] := by decide

#print axioms PP12Shapes.order5
#print axioms PP12Shapes.order7
end PP12Shapes
