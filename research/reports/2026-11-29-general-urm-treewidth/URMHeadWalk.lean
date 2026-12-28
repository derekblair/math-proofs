import URMHeadQuery
import URMForwardWalk

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
open Routing
variable {m : ℕ}

/-- Reuse the two tapes returned by the first solve. The trial
lemma supplies the identical pair after each subsequent probe. -/
def navigateFrom (n m r : ℕ) (t b : List Bool) (k : Bus (m+1))
    (es : List (Fin m)) (q d : Bus m) : Maps m :=
  let y := replay n m r t b
  let test : Test m := fun l p =>
    (trial n m r y.code y.bank y.result.out.value.data.objective k l p).test
  ⟨fun i => start y.result (Forward.unrank test es q d i),
    fun x => start y.result (Forward.rank test es q d x)⟩

theorem navigate_eq (n m r : ℕ) (t b : List Bool) (k : Bus (m+1))
    (es : List (Fin m)) (q d : Bus m) :
    navigateFrom n m r t b k es q d = maps n m r t b k es q d := by
  simp only [navigateFrom,replay_eq,trial_eq,Forward.unrank_eq,Forward.rank_eq,maps] <;> rfl

theorem down_paid (p : Test m) (c : ℕ) (h : ∀ q d, c ≤ credit (p q d))
    (es : List (Fin m)) (q d : Bus m) (x : Bus (m+1)) :
    es.length*c ≤ credit (down p es q d x) := by
  induction es generalizing q d x with
  | nil => simp
  | cons i es ih =>
    let a := p q (patchBit i false d)
    let b := balance x a.out.value
    let s := turn i b.value.2 q d
    have e := h q (patchBit i false d)
    have f := ih s.value.1 s.value.2 b.value.1
    simp only [credit,down,List.length_cons,Nat.succ_mul,s,b,a] at e f ⊢
    omega

theorem up_paid (p : Test m) (c : ℕ) (h : ∀ q d, c ≤ credit (p q d))
    (es : List (Fin m)) (q d x : Bus m) :
    es.length*c ≤ credit (up p es q d x) := by
  induction es generalizing q d with
  | nil => simp
  | cons i es ih =>
    let s := turn i (x i) q d
    have e := h q (patchBit i false d)
    have f := ih s.value.1 s.value.2
    simp only [credit,up,List.length_cons,Nat.succ_mul,s] at e f ⊢
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.navigate_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.down_paid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.up_paid
