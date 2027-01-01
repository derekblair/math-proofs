import URMHeadPrice

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
open Routing

/-- One block test at entry to each block and at exit, plus one
decision-list test per solve (including the initial solve). -/
def control (r len : ℕ) := (len+1)*(r+2)

theorem eval_writes (n m r : ℕ) (t b : List Bool) :
    r+2 ≤ 2*(evaluate n m r t b).writes := by
  have c : 1 ≤ cellBits n m := by unfold cellBits; omega
  have h : r ≤ r*cellBits n m := le_mul_of_one_le_right (Nat.zero_le _) c
  simp only [evaluate,emit_spec,record_length,(stack_extent n m r t b).2]
  omega

/-- Fold the two extra loop tests into the same proof as the
data traffic, with two more units per write. -/
def reserve {α : Type} (v : Measured α) := credit v + 2*v.writes

theorem test_writes (n m r : ℕ) (t b : List Bool) (w : Bus (n+1))
    (k : Bus (m+1)) (q d : Bus m) :
    r+2 ≤ 2*(query n m r t b w k q d).writes := by
  let x := condition (fetch (bankLayout n m) b).value q d
  have a := eval_writes n m r t (emit [] (frames (socketLayout n) x.value)).1
  dsimp only [x] at a
  simp only [query]
  omega

theorem down_tests {m : ℕ} (p : Test m) (c : ℕ) (h : ∀ q d, c ≤ 2*(p q d).writes)
    (es : List (Fin m)) (q d : Bus m) (x : Bus (m+1)) :
    es.length*c ≤ 2*(down p es q d x).writes := by
  induction es generalizing q d x with
  | nil => simp
  | cons i es ih =>
    let b := balance x (p q (patchBit i false d)).out.value
    let s := turn i b.value.2 q d
    have e := h q (patchBit i false d)
    have f := ih s.value.1 s.value.2 b.value.1
    simp only [down,List.length_cons,Nat.succ_mul,s,b] at f ⊢
    omega

theorem up_tests {m : ℕ} (p : Test m) (c : ℕ) (h : ∀ q d, c ≤ 2*(p q d).writes)
    (es : List (Fin m)) (q d x : Bus m) :
    es.length*c ≤ 2*(up p es q d x).writes := by
  induction es generalizing q d with
  | nil => simp
  | cons i es ih =>
    let s := turn i (x i) q d
    have e := h q (patchBit i false d)
    have f := ih s.value.1 s.value.2
    simp only [up,List.length_cons,Nat.succ_mul,s] at f ⊢
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.eval_writes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.test_writes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.down_tests
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.up_tests
