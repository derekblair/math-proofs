import URMDecisionFeed

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Routing
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)

/-- Turn onto vacated cells even if all the new bits differ. -/
theorem turn_free (xs ys f g w : List Bool) (len : xs.length = ys.length) :
    (Spindle.turn ⟨xs,f⟩ ⟨w,ys ++ g⟩).dst.free = g := by
  induction xs generalizing ys f w with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => simp at len
  | cons b xs ih =>
    cases ys with
    | nil => simp at len
    | cons a ys =>
      change (Spindle.turn ⟨xs,b::f⟩ ⟨b::w,ys ++ g⟩).dst.free = g
      exact ih ys _ _ (Nat.succ.inj len)

/-- No output head is allocated. Return the result on the
emptied left tape and leave the scratch ready for reuse. -/
def pairHeads (o : Mode) (l r : Head) (g : List Bool) (c : Bool) : Out :=
  let z := feed o l r ⟨[],g⟩ c
  let a := Spindle.turn z.temp z.left
  ⟨a.dst,z.right,a.src,z.carry,z.work+a.work⟩

def pairFee (o : Mode) (d : ℕ) := (14+gates o)*d+2

theorem pairHeads_spec {d : ℕ} (o : Mode) (x y : Bus d) (c : Bool) (g h k : List Bool) :
    let v := pairHeads o ⟨List.ofFn x,g⟩ ⟨List.ofFn y,h⟩ k c
    let u := expected o x y c
    v.left = ⟨u.1,g⟩ ∧ v.right = ⟨[],(List.ofFn y).reverse ++ h⟩ ∧
      v.temp.live = [] ∧ v.carry = u.2 ∧ v.work = pairFee o d ∧
      Spindle.cells v.temp ≤ k.length+d := by
  let z := feed o ⟨List.ofFn x,g⟩ ⟨List.ofFn y,h⟩ ⟨[],k⟩ c
  obtain ⟨l,r,bits,cy,fee,space⟩ := feed_spec o x y c g h ⟨[],k⟩
  have size : z.temp.live.length = d := by
    unfold z
    simp only [bits,List.append_nil,List.length_reverse,expected,List.length_ofFn]
  obtain ⟨idle,out,cost,cap,_⟩ := Spindle.turn_eq z.temp z.left
  have back : (Spindle.turn z.temp z.left).dst.free = g := by
    change z.left = _ at l
    rw [l]
    exact turn_free z.temp.live (List.ofFn x).reverse z.temp.free g []
      (by rw [size,List.length_reverse,List.length_ofFn])
  refine ⟨?_,r,idle,cy,?_,cap.le.trans ?_⟩
  · have word : (Spindle.turn z.temp z.left).dst.live = (expected o x y c).1 := by
      unfold z at out ⊢
      simpa only [bits,l,List.append_nil,List.reverse_reverse] using out
    exact congrArg₂ Head.mk word back
  · change z.work+(Spindle.turn z.temp z.left).work = _
    rw [cost,size]
    change z.work = _ at fee
    rw [fee,pairFee]
    ring
  · simpa only [Spindle.cells,List.length_nil,zero_add] using space

structure Word where
  bits : List Bool
  carry : Bool
  work : ℕ

def pair (o : Mode) (x y : List Bool) (c : Bool) : Word :=
  let v := pairHeads o ⟨x,[]⟩ ⟨y,[]⟩ [] c
  ⟨v.left.live,v.carry,v.work⟩

theorem pair_eq {d : ℕ} (o : Mode) (x y : Bus d) (c : Bool) :
    pair o (List.ofFn x) (List.ofFn y) c =
      ⟨(expected o x y c).1,(expected o x y c).2,pairFee o d⟩ := by
  obtain ⟨l,_,_,cy,fee,_⟩ := pairHeads_spec o x y c [] [] []
  simp only [pair,l,cy,fee]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.turn_free
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.pairHeads_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.pair_eq
