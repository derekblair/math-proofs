import HasseDivideDigit

/-! For a nonzero divisor and a zero initial remainder, the final
two little-endian words give the Euclidean quotient and remainder. -/
namespace HasseCounting.Stack.Div

def divide : List Bool → List Bool → List Bool → List Bool → List Bool × List Bool
  | [],_,z,w => (w,z)
  | e :: x,y,z,w =>
    let q := cmp e true y z
    divide x y (subtract q e y z) (q :: w)

theorem divide_spec (x y z w : List Bool) (h : z.length = y.length)
    (lt : value z < value y) (fit : 2*value y ≤ 2^y.length) :
    let ans := divide x y z w
    ans.1.length = w.length+x.length ∧ ans.2.length = y.length ∧ value ans.2 < value y ∧
    value x.reverse + 2^x.length*(value z+value w*value y) =
      value ans.2 + value ans.1*value y := by
  induction x generalizing z w with
  | nil => simpa [divide,value] using And.intro h lt
  | cons e x ih =>
    let q := cmp e true y z
    let r := subtract q e y z
    obtain ⟨u,v,f⟩ := subtract_spec e y z h lt fit
    obtain ⟨a,b,c,g⟩ := ih r (q :: w) u v
    refine ⟨a.trans (by simp only [List.length_cons]; omega),b,c,?_⟩
    rw [List.reverse_cons,value_append,List.length_reverse,List.length_cons,pow_succ]
    have t : value [e] = bit e := by simp [value]
    rw [t]
    change value r + bit q * value y = _ at f
    calc
      _ = value x.reverse + 2^x.length*((bit e + 2*value z) + 2*value w*value y) := by ring
      _ = value x.reverse + 2^x.length*(value r+value (q :: w)*value y) := by
        rw [← f,show value (q :: w) = bit q + 2*value w from rfl]
        ring
      _ = _ := g

def zeroes (y : List Bool) := List.replicate y.length false

theorem divide_exact (x y : List Bool) (pos : 0 < value y) (fit : 2*value y ≤ 2^y.length) :
    let ans := divide x y (zeroes y) []
    value ans.1 = value x.reverse / value y ∧
    value ans.2 = value x.reverse % value y := by
  obtain ⟨_,_,lt,e⟩ := divide_spec x y (zeroes y) [] (by simp [zeroes])
    (by simpa [zeroes,zero_word] using pos) fit
  have z : value (zeroes y) = 0 := zero_word _
  rw [z,value,Nat.zero_mul,Nat.add_zero,Nat.mul_zero,Nat.add_zero] at e
  dsimp only
  rw [e,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt lt,Nat.zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt]
  exact ⟨rfl,rfl⟩

end HasseCounting.Stack.Div
