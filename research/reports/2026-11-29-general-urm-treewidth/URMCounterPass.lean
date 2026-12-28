import URMSequentialBits

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape
/-- The left input and the scratch stack carry markers. The right
input has no markers. Both are little endian at entry. -/
def track : List Bool → List Bool → List Bool
  | [], s => false::s
  | x::xs, s => true::x::track xs s

theorem track_single (x : Bool) (xs s : List Bool) :
    true::x::track xs s = track (x::xs) s := rfl

structure Pass where
  left : List Bool
  right : List Bool
  scratch : List Bool
  carry : Bool
  gates : ℕ
  extra : ℕ

/-- Read the marker before either operand. Each matched pair costs
three reads, two writes, five movements and one marker decision.
The carry is held in finite control. -/
def forward : List Bool → List Bool → List Bool → Bool → ℕ → ℕ → Pass
  | false::s, t, r, c, g, p => ⟨s,t,r,c,g,p+3⟩
  | true::x::s, y::t, r, c, g, p =>
    let z := cell x y c
    forward s t (true::z.value.1::r) z.value.2 (g+z.gates) (p+11)
  | s, t, r, c, g, p => ⟨s,t,r,c,g,p⟩

theorem forward_eq {d : ℕ} (x y : Bus d) (c : Bool) (s t r u : List Bool) (g p : ℕ) :
    let z := ripple d x y c
    forward (track (List.ofFn x) s) (List.ofFn y ++ t) (track r u) c g p =
      ⟨s,t,track ((List.ofFn z.value.1).reverse ++ r) u,z.value.2,g+z.gates,p+11*d+3⟩ := by
  induction d generalizing c r g p with
  | zero => simp only [List.ofFn_zero,List.reverse_nil,List.nil_append,track,forward,ripple,
      mul_zero,add_zero]
  | succ d ih =>
    simp only [ripple,List.ofFn_succ,Fin.cases_zero,Fin.cases_succ,List.reverse_cons,
      List.append_assoc,List.cons_append,List.nil_append,track,forward]
    simp only [track_single,ih,add_assoc]
    <;> congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.track_single
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.forward_eq
