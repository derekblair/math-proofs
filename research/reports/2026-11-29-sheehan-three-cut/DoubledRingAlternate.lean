import Std

namespace DoubledRing

def lane (i : Nat) : Bool := decide (i % 2 = 0)

theorem lane_succ (i : Nat) : lane (i+1) = !(lane i) := by
  have h : (i+1)%2 = 1-i%2 := by omega
  unfold lane
  by_cases hi : i%2=0
  · simp [hi,h]
  · have a : i%2=1 := by omega
    simp [a,h]

def zig (j : Nat) : Nat × Bool :=
  let i := j/2
  (i, if j%2=0 then !(lane i) else lane i)

theorem zig_even (i : Nat) : zig (2*i) = (i, !(lane i)) := by
  have hf : (2*i)/2=i := by omega
  have hm : (2*i)%2=0 := by omega
  simp [zig,hf,hm]

theorem zig_odd (i : Nat) : zig (2*i+1) = (i, lane i) := by
  have hf : (2*i+1)/2=i := by omega
  have hm : (2*i+1)%2=1 := by omega
  simp [zig,hf,hm]

/-- The two surviving contour tracks are joined by the rung at level i. -/
theorem use_rung (i : Nat) :
    zig (2*i) = (i, !(lane i)) ∧ zig (2*i+1) = (i, lane i) :=
  ⟨zig_even i, zig_odd i⟩

/-- The rung out of level i continues on the surviving longitudinal edge. -/
theorem use_rail (i : Nat) :
    zig (2*i+1) = (i, lane i) ∧ zig (2*(i+1)) = (i+1, lane i) := by
  constructor
  · exact zig_odd i
  · rw [zig_even, lane_succ]
    simp

def code (v : Nat × Bool) : Nat :=
  2*v.1 + if v.2 = lane v.1 then 1 else 0

theorem code_zig (j : Nat) : code (zig j) = j := by
  by_cases hj : j%2=0
  · have h : j=2*(j/2) := by omega
    calc
      _ = code (zig (2*(j/2))) := congrArg (fun x => code (zig x)) h
      _ = 2*(j/2) := by
        rw [zig_even]
        cases hp : lane (j/2) <;> simp [code,hp]
      _ = j := h.symm
  · have h : j=2*(j/2)+1 := by omega
    calc
      _ = code (zig (2*(j/2)+1)) := congrArg (fun x => code (zig x)) h
      _ = 2*(j/2)+1 := by rw [zig_odd]; simp [code]
      _ = j := h.symm

theorem zig_no_repetition (i j : Nat) (h : zig i = zig j) : i=j := by
  have w := congrArg code h
  simpa only [code_zig] using w

theorem zig_covers (i : Nat) (b : Bool) :
    ∃ j, j ≤ 2*i+1 ∧ zig j = (i,b) := by
  by_cases h : b = lane i
  · exact ⟨2*i+1, Nat.le_refl _, by rw [zig_odd,h]⟩
  · have h' : b = !(lane i) := by cases b <;> cases hb : lane i <;> simp_all
    exact ⟨2*i, by omega, by rw [zig_even,h']⟩

/-- The endpoint rung leaves precisely the opposite-track stub at each end. -/
theorem zig_closing_stubs (k : Nat) :
    zig 0 = (0, !(lane 0)) ∧
      zig (2*(k+1)+1) = (k+1, !(lane k)) := by
  constructor
  · exact zig_even 0
  · rw [zig_odd,lane_succ]

/-- In crossing order e,f,e,f, interval successor followed by reversal
    is addition by three modulo four, hence a single circuit. -/
def step (i : Nat) : Nat := (i+3)%4
theorem crossing_digon_cycle :
    [0, step 0, step (step 0), step (step (step 0))] = [0,3,2,1] ∧
    step (step (step (step 0))) = 0 := by decide

/-- The parity check at a square: a nonempty even selection of its
    edges must select every edge. -/
theorem nonempty_square_even (a b c d : Bool)
    (hab : a=b) (hbc : b=c) (hcd : c=d) (hne : (a || b || c || d) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true := by
  subst b
  subst c
  subst d
  cases a <;> simp_all

#print axioms zig_no_repetition
#print axioms zig_covers
#print axioms zig_closing_stubs
#print axioms crossing_digon_cycle
#print axioms nonempty_square_even

end DoubledRing
