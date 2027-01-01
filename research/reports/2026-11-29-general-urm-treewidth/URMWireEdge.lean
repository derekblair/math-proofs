import URMWireStage
import URMSerialZip

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire
open KeyBits Routing CodeGen.Roster
open Sequential (frames_length)
open Sequential.Serial (duplicate_eq forkFee zipPass zipPass_eq passFee dropWord dropWord_eq)
open Sequential.Serial.Memory.Frame (marks)
open Sequential.Serial.Ribbon.Raw.Storage (portCopy portCopy_eq)

variable {b n m : ℕ}

def test (m w : ℕ) (xs i j : List Bool) :=
  let r := Align.skipBits (gap m w) xs 0
  let z := portCopy r.1
  let u := rank w i z.kept 0
  let v := rank w j z.made 0
  let h := compareAll u.1 v.1 false 0
  (h.1,r.2+z.extra+u.2+v.2+h.2)

def testFee (b m w x y : ℕ) :=
  (4*gap m w+1)+forkFee ((b+m)*w)+rankFee (b+m) w x+rankFee (b+m) w y+(8*w+3)

theorem test_eq (s : Row b n m) (x y : Fin b) :
    let w := fieldWidth b n m
    let d := slotDepth b (b+(n+0)) (m+1)
    test m w (columns s ++ ranks s) (marks x.val) (marks y.val) =
      ((equalWord (digits d (vertexRank s x)) (digits d (vertexRank s y))).value,
        testFee b m w x.val y.val) := by
  intro w d
  have skip := Align.skip_eq (columns s) (ranks s) 0
  rw [columns_length] at skip
  have read (i : Fin b) : rank w (marks i.val) (ranks s) 0 =
      (List.ofFn (Canon.rankBus (Canon.pins s) (.inl i)),0+rankFee (b+m) w i.val) :=
    rank_eq (Canon.pins s).2.2.2.2 (finSumFinEquiv (.inl i : Fin b ⊕ Fin m)) 0
  have len : (ranks s).length = (b+m)*w := frames_length _ _
  simp only [test,skip,portCopy_eq,duplicate_eq,len,read,same,testFee,zero_add,w,d]

structure EdgeResult where
  kept : List Bool
  rest : List Bool
  active : Bool
  allowed : Bool
  next : List Bool
  work : ℕ

/-- Both taps read unmodified coverage, including at coincident
slots. The last two passes OR the selectors and update the spare
coverage tape. The six scalar gates retain separate result flags. -/
def edge (b m w : ℕ) (take : Bool) (xs tags : List Bool) : EdgeResult :=
  let a := stage b xs
  let u := tap a.a a.c tags [] [] 0
  let v := tap a.a' a.c' u.rest [] [] 0
  let r := test m w a.body u.index v.index
  let free := Bool.xor (u.covered || v.covered) true
  let ok := Bool.xor take true || (free && r.1)
  let h := zipPass (fun l k => l || k) 1 u.mask v.mask
  let t := zipPass (fun c hit => c || (take && hit)) 2 a.next h.bits
  let p := dropWord a.spare (a.work+u.work+v.work+r.2+h.extra+h.gates+t.extra+t.gates+6)
  ⟨a.kept,v.rest,u.active && v.active,ok,t.bits,p⟩

def edgeFee (b n m x y : ℕ) :=
  setup b n m+2*(19*b+3)+testFee b m (fieldWidth b n m) x y+
    2*passFee b+3*b+6+(3*b+1)

theorem edge_eq (s : Row b n m) (x y : Fin b) (take : Bool) (rest : List Bool) :
    let g := (edgeGuard s x y take (slotDepth b (b+(n+0)) (m+1))).value
    edge b m (fieldWidth b n m) take (payload s) (tag x.val (tag y.val rest)) =
      ⟨payload s,rest,g.1,g.2.1,List.ofFn g.2.2,edgeFee b n m x.val y.val⟩ := by
  intro g
  have combine : (fun i => hot x i || hot y i) =
      fun i => decide (i = x ∨ i = y) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [hot,Bool.or_eq_true,decide_eq_true_eq]
  simp only [edge,stage_eq,tap_eq,List.reverse_nil,List.nil_append,List.append_nil,
    List.length_nil,zero_add,mul_zero,add_zero,test_eq,zipPass_eq,combine,dropWord_eq,
    List.length_ofFn,g,edgeGuard,edgeFee]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire.test_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire.edge_eq
