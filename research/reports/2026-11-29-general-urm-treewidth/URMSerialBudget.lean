import URMSerialWalk
import URMSerialTrial

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open Routing
variable {m : ℕ}

theorem down_lower (p : Test m) (c : ℕ) (h : ∀ q d, c ≤ 13*(p q d).out.gates)
    (es : List (Fin m)) (q d : Bus m) (x : Bus (m+1)) :
    es.length*(c+downFee m) ≤ 15*(down p es q d x).out.gates := by
  induction es generalizing q d x with
  | nil => simp
  | cons i es ih =>
    let b := balance x (p q (patchBit i false d)).out.value
    let s := turn i b.value.2 q d
    have a := h q (patchBit i false d)
    have f := ih s.value.1 s.value.2 b.value.1
    rw [List.length_cons,Nat.succ_mul]
    have room : downFee m ≤ 15*(9*(m+1)+6*m) := by unfold downFee; omega
    simp only [down,s,b,turn_gates,balance_gates] at f ⊢
    omega

theorem up_lower (p : Test m) (c : ℕ) (h : ∀ q d, c ≤ 13*(p q d).out.gates)
    (es : List (Fin m)) (q d x : Bus m) :
    es.length*(c+upFee m) ≤ 15*(up p es q d x).out.gates := by
  induction es generalizing q d with
  | nil => simp
  | cons i es ih =>
    let s := turn i (x i) q d
    have a := h q (patchBit i false d)
    have f := ih s.value.1 s.value.2
    rw [List.length_cons,Nat.succ_mul]
    have room : upFee m ≤ 15*(6*(m+1)+6*m) := by unfold upFee; omega
    simp only [up,s,turn_gates,offset_gates] at f ⊢
    omega

def extra (n m r move : ℕ) := r*fee n m + m*(probeFee n m r+move)

theorem maps_lower (n m r : ℕ) (t b : List Bool) (k : Bus (m+1)) (q d : Bus m) :
    let z := maps n m r t b k (List.finRange m) q d
    (∀ i, extra n m r (downFee m) ≤ 15*(z.unrank i).out.gates) ∧
    (∀ M, extra n m r (upFee m) ≤ 15*(z.rank M).out.gates) := by
  let y := evaluate n m r t b
  let p := query n m r t b y.out.value.data.objective k
  have ok : ∀ l u, probeFee n m r ≤ 13*(p l u).out.gates :=
    query_lower r t b y.out.value.data.objective k
  have base := eval_lower n m r t b
  constructor
  · intro i
    have h := down_lower p _ ok (List.finRange m) q d i
    simp only [maps,start,extra,p,y,List.length_finRange] at h ⊢
    omega
  · intro M
    have h := up_lower p _ ok (List.finRange m) q d M
    simp only [maps,start,extra,p,y,List.length_finRange] at h ⊢
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.down_lower
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.up_lower
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.maps_lower
