import URMCounterPass

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape
structure Reversed where
  out : List Bool
  rest : List Bool
  extra : ℕ

/-- Undo the reversal directly into the low end of a plain word.
Charge a read and move on the stop as well as its branch. -/
def unload : List Bool → List Bool → ℕ → Reversed
  | false::xs, s, p => ⟨s,xs,p+3⟩
  | true::x::xs, s, p => unload xs (x::s) (p+7)
  | xs, s, p => ⟨s,xs,p⟩

theorem unload_eq (xs s t : List Bool) (p : ℕ) :
    unload (track xs s) t p = ⟨xs.reverse ++ t,s,p+7*xs.length+3⟩ := by
  induction xs generalizing t p with
  | nil => rfl
  | cons x xs ih =>
    simp only [track,unload,ih,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons]
    congr 1 <;> omega

structure Result where
  left : List Bool
  right : List Bool
  scratch : List Bool
  out : List Bool
  carry : Bool
  gates : ℕ
  extra : ℕ

def execute (x y scratch dst : List Bool) (c : Bool) :=
  let a := forward x y (false::scratch) c 0 2
  let z := unload a.scratch dst a.extra
  Result.mk a.left a.right z.rest z.out a.carry a.gates z.extra

/-- All three source tails survive. The result precedes an
arbitrary output suffix. There is no runtime width argument. -/
theorem execute_eq {d : ℕ} (x y : Bus d) (c : Bool) (s t u dst : List Bool) :
    let z := ripple d x y c
    execute (track (List.ofFn x) s) (List.ofFn y ++ t) u dst c =
      ⟨s,t,u,List.ofFn z.value.1 ++ dst,z.value.2,z.gates,18*d+8⟩ := by
  have start : false::u = track [] u := rfl
  simp only [execute,start,forward_eq,List.append_nil,unload_eq,List.reverse_reverse,
    List.length_reverse,List.length_ofFn,zero_add]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.unload_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.execute_eq
