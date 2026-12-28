import URMAlignRead

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
open KeyBits
open Sequential.Serial (duplicate_eq forkFee)
open Sequential.Serial.Ribbon.Raw.Storage (portCopy portCopy_eq)

structure Child where
  kept : List Bool
  density : List Bool
  own : List Bool
  other : List Bool
  ranks : List (List Bool)
  rest : List Bool
  work : ℕ

/-- Keep the payload for later proposals. Distribute the reversed
mask three ways before skipping to the first old rank. The third
mask will enable positions on the opposite side of a join. -/
def child (b m w q j : ℕ) (xs : List Bool) : Child :=
  let p := portCopy xs
  let f := Offer.fan b p.made [] [] [] 0
  let s := skipBits (span b m w) f.rest 0
  let r := readRanks (b+m) w s.1
  let a := enable q f.main
  let c := enable m f.first
  let e := enable j f.second
  ⟨p.kept,a.1,c.1,e.1,r.all,r.rest,p.extra+f.work+s.2+r.work+a.2+c.2+e.2⟩

def childFee (b n m q j : ℕ) :=
  let w := fieldWidth b n m
  forkFee (rowWidth b n m)+(10*b+1)+(4*span b m w+1)+((b+m)*(25*w+5)+1)+
    (3*q+5*b+2)+(3*m+5*b+2)+(3*j+5*b+2)

variable {b n m : ℕ}

theorem child_eq (q j : ℕ) (x : Bus (rowWidth b n m)) :
    let p := (Canon.layout b n m).parse x
    child b m (fieldWidth b n m) q j (List.ofFn x) =
      ⟨List.ofFn x,(positions b q).map (live (flags p)),(positions b m).map (live (flags p)),
        (positions b j).map (live (flags p)),
        (positions b m).map (fun i => List.ofFn (Canon.rankBus p i)),[],childFee b n m q j⟩ := by
  intro p
  let r := Sequential.frames (Routing.raw (fieldWidth b n m)) p.2.2.2.2
  have shape : List.ofFn x = List.ofFn (flags p) ++ (middle p ++ r) := by
    rw [← flags_eq p]
    exact payload_split (b := b) (n := n) (m := m) x
  have first := Offer.fan_eq (List.ofFn (flags p)) (middle p ++ r) [] [] [] 0
  rw [List.length_ofFn,← shape] at first
  have nextBits := skip_eq (middle p) r 0
  rw [middle_length] at nextBits
  have last := readRanks_eq p.2.2.2.2 []
  rw [List.append_nil,ranks_eq p] at last
  change readRanks (b+m) (fieldWidth b n m) r = _ at last
  simp only [child,portCopy_eq,duplicate_eq,first,nextBits,last,List.append_nil,enable_eq,
    List.length_ofFn,childFee,zero_add]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.child_eq
