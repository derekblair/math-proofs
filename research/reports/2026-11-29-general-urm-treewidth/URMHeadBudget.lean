import URMHeadControl
import URMHeadGuard

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
open Routing

theorem start_tests {n m : ℕ} {α : Type} (y : Result n m) (v : Measured α)
    (r len : ℕ) (a : r+2 ≤ 2*y.writes) (b : len*(r+2) ≤ 2*v.writes) :
    control r len ≤ 2*(start y v).writes := by
  simp only [control,add_mul,one_mul,start]
  omega

theorem control_paid (n m r : ℕ) (t b : List Bool) (k : Bus (m+1))
    (es : List (Fin m)) (q d : Bus m) :
    let z := navigateFrom n m r t b k es q d
    (∀ i, control r es.length ≤ 2*(z.unrank i).writes) ∧
    (∀ x, control r es.length ≤ 2*(z.rank x).writes) := by
  let y := evaluate n m r t b
  let p := query n m r t b y.out.value.data.objective k
  have h : ∀ l u, r+2 ≤ 2*(p l u).writes :=
    test_writes n m r t b y.out.value.data.objective k
  have a := eval_writes n m r t b
  rw [navigate_eq]
  exact ⟨fun i => start_tests y _ r es.length a (down_tests p _ h es q d i),
    fun x => start_tests y _ r es.length a (up_tests p _ h es q d x)⟩

def charge (n m r len : ℕ) := walkFee n m r len + control r len

theorem charge_paid (n m r : ℕ) (t b : List Bool) (k : Bus (m+1))
    (es : List (Fin m)) (q d : Bus m) :
    let z := navigateFrom n m r t b k es q d
    (∀ i, charge n m r es.length ≤ reserve (z.unrank i)) ∧
    (∀ x, charge n m r es.length ≤ reserve (z.rank x)) := by
  obtain ⟨lo,hi⟩ := walk_paid n m r t b k es q d
  obtain ⟨a,c⟩ := control_paid n m r t b k es q d
  exact ⟨fun i => Nat.add_le_add (lo i) (a i),fun x => Nat.add_le_add (hi x) (c x)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.start_tests
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.control_paid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.charge_paid
