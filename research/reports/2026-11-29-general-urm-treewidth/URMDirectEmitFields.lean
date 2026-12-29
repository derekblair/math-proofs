import URMDirectCarry

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry
open KeyBits
open Returns (putPair)

/-- The plain head is empty during emission. Fill it backwards,
starting at a stop, then turn it onto the key or seed body. -/
def scratch (xs : List Bool) := cells xs.reverse [false]

def fieldLeg (xs body tmp dst : List Bool) (n : ℕ)
    (a d : List Bool) (idle limit : ℕ) :=
  let bits := scratch xs
  leg .marked ⟨bits,tmp.drop bits.length⟩ ⟨body,dst⟩ n (turn true bits body n)
    a d idle limit

theorem field_leg (xs body tmp dst : List Bool) (n idle limit : ℕ)
    (room : tmp.length+body.length+dst.length+4*xs.length+1+idle ≤ limit) :
    ∃ a d, fieldLeg xs body tmp dst n a d idle limit ∧
      a.length ≤ tmp.length+2*xs.length+1 ∧ d.length ≤ dst.length := by
  let bits := scratch xs
  obtain ⟨a,d,eq,src,out⟩ := marked_head xs.reverse [] (tmp.drop bits.length) body dst n
  change drive .marked (xs.reverse.length+1) ⟨bits,tmp.drop bits.length⟩ ⟨body,dst⟩ n =
    some ⟨⟨(turn true bits body n).rest,a⟩,⟨(turn true bits body n).out,d⟩,
      (turn true bits body n).cost⟩ at eq
  have empty : (turn true bits body n).rest = [] := by simp only [bits,scratch,turn_marked]
  rw [empty] at eq
  simp only [List.length_drop,List.length_reverse] at src out
  refine ⟨a,d,⟨⟨xs.reverse.length+1,eq⟩,?_⟩,by omega,by omega⟩
  intro j
  have h := (drive_room .marked _ _ _ _ eq).2 j
  change pairExtent (pauseTransfer .marked j ⟨bits,tmp.drop bits.length⟩ ⟨body,dst⟩) ≤
    bits.length + (tmp.drop bits.length).length + dst.length +
      (turn true bits body n).out.length at h
  simp only [bits,scratch,turn_marked,cells_length,List.length_drop,List.length_reverse,
    List.length_cons,List.length_nil] at h ⊢
  omega

/-- The row, key and pile tapes stay idle throughout a group
seal. Unlike the final seal the parent counter remains live. -/
def sealLeg (z : Bank) (f : FreeSides) (a d : List Bool) (idle limit : ℕ) :=
  let dst := putPair true false ⟨z.acts,f.acts⟩
  let r := sealMarks z.items z.acts z.cost
  (∃ j, drive .unary j ⟨z.items,f.items⟩ dst (z.cost+4) =
    some ⟨⟨r.rest,a⟩,⟨r.out,d⟩,r.cost⟩) ∧
  ∀ j, pairExtent (pauseTransfer .unary j ⟨z.items,f.items⟩ dst) + idle ≤ limit

theorem seal_leg (z : Bank) (f : FreeSides) (i : ℕ) (s : List Bool)
    (tags : z.items = tag i s) (idle limit : ℕ)
    (room : z.items.length+f.items.length+z.acts.length+f.acts.length+2*i+2+idle ≤ limit) :
    ∃ a d, sealLeg z f a d idle limit ∧ a.length = f.items.length+(i+1) ∧
      d.length ≤ f.acts.length := by
  obtain ⟨a,d,eq,src,out⟩ := unary_head i s f.items (true::false::z.acts)
    f.acts.tail.tail (z.cost+4)
  rw [← tags] at eq
  simp only [List.length_tail] at out
  refine ⟨a,d,⟨⟨i+1,eq⟩,?_⟩,src,by omega⟩
  intro j
  have h := (drive_room .unary _ _ _ _ eq).2 j
  change pairExtent (pauseTransfer .unary j ⟨z.items,f.items⟩
    ⟨true::false::z.acts,f.acts.tail.tail⟩) ≤ z.items.length + f.items.length +
      f.acts.tail.tail.length + (sealMarks z.items z.acts z.cost).out.length at h
  simp only [tags,seal_eq,cells_length,tag_length,List.length_nil,List.length_tail,
    putPair,Returns.putBit] at room h ⊢
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.field_leg
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.seal_leg
