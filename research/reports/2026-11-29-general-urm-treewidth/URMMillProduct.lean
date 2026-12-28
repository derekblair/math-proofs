import URMMillRow

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)

variable {d r : ℕ}

/-- The suffix is essential. Recursing on the high part of the
multiplier leaves its low bit waiting on the same head. -/
theorem digits_path (x : Bus d) (y : Bus r) (bs : List Bool) :
    Segment .pick (ready ((List.ofFn y).reverse ++ bs) x (zero d))
      (r*(2*d+3)) (r*(31*d+5)) .pick (ready bs x (multiply d x r y).value) := by
  induction r generalizing bs with
  | zero =>
    simp only [List.ofFn_zero,List.reverse_nil,List.nil_append,zero_mul,multiply]
    exact fun f => ⟨f,Path.nil _⟩
  | succ r ih =>
    let t := fun i : Fin r => y i.succ
    rw [List.ofFn_succ,List.reverse_cons,List.append_assoc,List.singleton_append,
      Nat.succ_mul r (2*d+3),Nat.succ_mul r (31*d+5)]
    exact (ih t (y 0::bs)).join (digit_path bs (y 0) x (multiply d x r t).value)

def steps (d r : ℕ) := 2*d*r+3*d+4*r+5
def price (d r : ℕ) := 31*d*r+20*d+10*r+5

def input (xs ys : List Bool) : Words := ⟨ys,[],xs,[],[],[]⟩
def output (zs : List Bool) : Words := ⟨[],[],[],zs,[],[]⟩

theorem product_path (x : Bus d) (y : Bus r) :
    Segment .load (input (List.ofFn x) (List.ofFn y)) (steps d r) (price d r)
      .halt (output (List.ofFn (multiply d x r y).value)) := by
  let z := (multiply d x r y).value
  have a := load_path (List.ofFn y) [] (List.ofFn x)
  have b := start_path (List.ofFn y).reverse x
  have c := digits_path x y []
  have p : Segment .pick (ready [] x z) 1 1 .clear (ready [] x z) :=
    single fun f => ⟨f,rfl⟩
  have e := clear_path (List.ofFn x) (List.ofFn z)
  simp only [List.append_nil,List.length_ofFn] at a c e
  exact ((((a.join b).join c).join p).join e).count (by unfold steps; ring)
    (by unfold price; ring)

theorem price_le (d r : ℕ) : price d r ≤ timesFee d r := by
  rw [times_closed]
  simp only [price,mul_assoc]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.digits_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.product_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.price_le
