import URMHeadWalk

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
open Routing

def walkFee (n m r len : ℕ) := evalFee n m r + len*probeFee n m r

theorem start_paid {α : Type} {n m : ℕ} (y : Result n m) (v : Measured α)
    {a b : ℕ} (p : a ≤ 12*y.reads+8*y.out.gates+3*y.writes) (q : b ≤ credit v) :
    a+b ≤ credit (start y v) := by
  simp only [credit,start] at q ⊢
  omega

/-- The bound holds without a correctness or padding promise.
There is just one initial evaluation in either direction. -/
theorem walk_paid (n m r : ℕ) (t b : List Bool) (k : Bus (m+1))
    (es : List (Fin m)) (q d : Bus m) :
    let z := navigateFrom n m r t b k es q d
    (∀ i, walkFee n m r es.length ≤ credit (z.unrank i)) ∧
    (∀ x, walkFee n m r es.length ≤ credit (z.rank x)) := by
  let y := evaluate n m r t b
  let p := query n m r t b y.out.value.data.objective k
  have h : ∀ l u, probeFee n m r ≤ credit (p l u) :=
    query_paid r t b y.out.value.data.objective k
  have a := eval_paid n m r t b
  rw [navigate_eq]
  exact ⟨fun i => start_paid y _ a (down_paid p _ h es q d i),
    fun x => start_paid y _ a (up_paid p _ h es q d x)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.start_paid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.walk_paid
