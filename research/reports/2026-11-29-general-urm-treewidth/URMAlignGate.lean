import URMAlignMerge

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
open KeyBits
open Sequential.Serial (forkFee)

variable (b n k m j : ℕ)

def unaryFee :=
  let q := m+1
  childFee b n m q 0 + Offer.fee (b+q) (slotDepth b b q) +
    (4*(b+q)+1) + (forkFee (b+m)+(8*(b+m)+2))

def pairFee :=
  let q := m+j
  childFee b n m q j + childFee b k j 0 0 + Offer.fee (b+q) (slotDepth b b q) +
    (4*(b+q)+1) + (forkFee (b+m)+(8*(b+m)+2)) + (8*(b+j)+2)

/-- No bus projection. The new occurrence goes only to density. -/
def one (xs bits : List Bool) :=
  let x := child b m (fieldWidth b n m) (m+1) 0 xs
  let z := Offer.route b 1 m 0 (slotDepth b b (m+1)) bits
  let r := probes x.density z.all
  let l := leftSlots x.own x.ranks z.left
  let a := dense r.1
  let c := side l.1
  (a.1 && c.1,a.2+c.2+1+(x.work+z.work+r.2+l.2))

/-- Left enables on the right fold, right enables on the old
right comparison. Compatibility is still delivered on every visit. -/
def two (cached : Bool) (xs ys bits : List Bool) :=
  let x := child b m (fieldWidth b n m) (m+j) j xs
  let y := child b j (fieldWidth b k j) 0 0 ys
  let z := Offer.route b 0 m j (slotDepth b b (m+j)) bits
  let r := probes x.density z.all
  let l := leftSlots x.own x.ranks z.left
  let t := slots x.other y.own y.ranks z.right
  let a := dense r.1
  let c := side l.1
  let e := side t.1
  let ok := deliver cached
  (ok.1 && (a.1 && (c.1 && e.1)),ok.2+a.2+c.2+e.2+3+
    (x.work+y.work+z.work+r.2+l.2+t.2))

theorem one_eq (x : Bus (rowWidth b n m)) (z : Fin (b+(m+1)) → Bus (slotDepth b b (m+1))) :
    one b n m (List.ofFn x) (Offer.flat z) =
      ((insertGate b n m x z).value,singleFee b n m+unaryFee b n m) := by
  simp only [one,child_eq (b := b) (n := n) (m := m),Offer.unary_eq,
    probes_eq (b := b) (m := m+1) (flags ((Canon.layout b n m).parse x)) (fun i => z (finSumFinEquiv i)),
    leftSlots_eq,(positions_spec b (m+1)).2.2,unaryFee]
  exact congrArg (fun a : Bool × ℕ => (a.1,a.2+unaryFee b n m)) (single_eq b n m x z)

theorem two_eq (x : Bus (rowWidth b n m)) (y : Bus (rowWidth b k j))
    (z : Fin (b+(m+j)) → Bus (slotDepth b b (m+j))) :
    let p := (Canon.layout b n m).parse x
    let u := (Canon.layout b k j).parse y
    two b n k m j (Emit.report (Emit.run (Emit.entry p u))).ok
      (List.ofFn x) (List.ofFn y) (Offer.flat z) =
      ((joinGate b n k m j x y z).value,jointFee b n k m j+pairFee b n k m j) := by
  intro p u
  simp only [two,child_eq (b := b) (n := n) (m := m),child_eq (b := b) (n := k) (m := j),
    Offer.binary_eq,probes_eq (b := b) (m := m+j) (flags p) (fun i => z (finSumFinEquiv i)),
    leftSlots_eq,slots_eq,(positions_spec b (m+j)).2.2,
    (positions_spec b j).2.2,pairFee]
  exact congrArg (fun a : Bool × ℕ => (a.1,a.2+pairFee b n k m j)) (joint_eq b n k m j x y z)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.one_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.two_eq
