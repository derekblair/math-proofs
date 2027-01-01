import HasseDivider

/-! At width w each dividend bit costs one dispatch and four
passes of w+1 transitions. Only one final dispatch is needed,
independent of the population magnitudes. -/
namespace HasseCounting.Stack.Div
open HasseCounting.Stack.Mul

def ticks (n w : ℕ) := n*(4*w+5)+1

variable {K L : Type} [DecidableEq K] (s : Store K) (p : Program (Reg K) L)
    (start : L) (test : Check L) (back : Bool → Bool → L)
    (sub : Check L) (rewind exit : L)

structure Linked : Prop where
  enter : p start = dispatch test exit
  check : ∀ e a g, p (test e a g) = compareCode test back e a g
  resume : ∀ e q, p (back e q) = Mul.restore (back e q) (sub q e q)
  update : ∀ q a c, p (sub q a c) = subtractCode sub rewind q a c
  again : p rewind = Mul.restore rewind start

theorem divide_trace (code : Linked p start test back sub rewind exit)
    (x y z w : List Bool) (h : z.length = y.length)
    (lt : value z < value y) (fit : 2*value y ≤ 2^y.length) :
    let ans := divide x y z w
    Trace p (some start) (mem (data s w) x y z [] []) (some exit)
      (mem (data s ans.1) [] y ans.2 [] []) (ticks x.length y.length) := by
  induction x generalizing z w with
  | nil =>
    simp only [List.length_nil,ticks,Nat.zero_mul]
    refine .step ?_ .refl
    simp [code.enter,dispatch,execute,mem,divide]
  | cons e x ih =>
    let q := cmp e true y z
    let r := subtract q e y z
    obtain ⟨sz,less,_⟩ := subtract_spec e y z h lt fit
    have a := compare_trace s p test back code.check w x y z [] [] e e true h
    have b := backwards (data s (q :: w)) p _ _ (code.resume e q)
      x [] [] y.reverse z.reverse (by simpa using h)
    have c := subtract_trace s p sub rewind code.update (q :: w) x y z [] [] q e q h
    have d := backwards (data s (q :: w)) p _ _ code.again
      x [] [] y.reverse r.reverse (by simpa using sz)
    simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at a b c d
    have full := (((a.append b).append c).append d).append (ih r (q :: w) sz less)
    dsimp only
    rw [List.length_cons,show ticks (x.length+1) y.length =
      ticks x.length y.length + (y.length+1+(y.length+1+(y.length+1+(y.length+1)))) + 1 by
        unfold ticks; rw [Nat.succ_mul]; omega]
    refine .step ?_ full
    simp [code.enter,dispatch,execute,mem]

theorem divide_result (code : Linked p start test back sub rewind exit)
    (x y : List Bool) (pos : 0 < value y) (fit : 2*value y ≤ 2^y.length) :
    ∃ q r, Trace p (some start) (mem (data s []) x y (zeroes y) [] []) (some exit)
        (mem (data s q) [] y r [] []) (ticks x.length y.length) ∧
      value q = value x.reverse / value y ∧ value r = value x.reverse % value y :=
  ⟨_,_,divide_trace s p start test back sub rewind exit code x y (zeroes y) []
    (by simp [zeroes]) (by simpa [zeroes,zero_word] using pos) fit,divide_exact x y pos fit⟩

end HasseCounting.Stack.Div
