import URMDirectEmitFields

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry
open KeyBits

/-- All free sides, including the idle archive and the plain
head reused for field reversals. Add the live archive separately. -/
def occupied (z : Bank) (f : FreeSides) :=
  z.pile.length + z.rows.length + z.keys.length + z.items.length + z.acts.length + f.size

def beside (z : Bank) (f : FreeSides) (xs : List Bool) :=
  f.archive.length + z.pile.length + (2*xs.length+2) + f.pile.length +
    z.rows.length + f.rows.length + z.items.length + f.items.length

def appendRow (z : Bank) (xs ys : List Bool) (f g : FreeSides) (limit : ℕ) :=
  let k := copyKey xs z.pile z.keys z.cost
  let idle := beside z f xs
  ∃ a d u v : List Bool,
    fieldLeg xs z.keys f.plain f.keys (z.cost+6+8*xs.length)
      a d (idle+z.acts.length+f.acts.length) limit ∧
    fieldLeg ys z.acts a f.acts (k.2.2+2+4*ys.length)
      u v (idle+k.2.1.length+d.length) limit ∧
    g = ⟨f.archive,f.pile.drop (2*xs.length+2),f.rows.tail,d,f.items.tail,v,u⟩

/-- Include both temporary reversals and the simultaneous pile
writes. The old pile free length is charged even during overwrite. -/
theorem append_row (z : Bank) (xs ys : List Bool) (f : FreeSides) :
    let r := accept xs ys z
    let limit := occupied z f + (17*xs.length + 13*ys.length + 18)
    r.cost = z.cost + (17*xs.length + 13*ys.length + 18) ∧
      ∃ g, appendRow z xs ys f g limit ∧ occupied r g ≤ limit := by
  intro r limit
  let idle := beside z f xs
  let k := copyKey xs z.pile z.keys z.cost
  have first : f.plain.length + z.keys.length + f.keys.length + 4*xs.length + 1 +
      (idle+z.acts.length+f.acts.length) ≤ limit := by
    simp only [limit,occupied,idle,beside,FreeSides.size]
    omega
  obtain ⟨a,d,key,left,right⟩ := field_leg xs z.keys f.plain f.keys
    (z.cost+6+8*xs.length) _ _ first
  have second : a.length + z.acts.length + f.acts.length + 4*ys.length + 1 +
      (idle+k.2.1.length+d.length) ≤ limit := by
    simp only [limit,occupied,idle,beside,FreeSides.size,k,copyKey_eq,cells_length]
    omega
  obtain ⟨u,v,act,src,dst⟩ := field_leg ys z.acts a f.acts (k.2.2+2+4*ys.length) _ _ second
  refine ⟨?_,⟨f.archive,f.pile.drop (2*xs.length+2),f.rows.tail,d,f.items.tail,v,u⟩,
    ⟨a,d,u,v,key,act,rfl⟩,?_⟩
  all_goals
    simp only [limit,occupied,FreeSides.size,r,accept,copyKey_eq,prependField_eq,cells_length,
      List.length_reverse,List.length_cons,List.length_tail,List.length_drop]
    omega

def aside (z : Bank) (f : FreeSides) :=
  f.archive.length + z.pile.length + f.pile.length + z.rows.length + f.rows.length +
    z.keys.length + f.keys.length + f.plain.length

def endFrame (z : Bank) (f g : FreeSides) (limit : ℕ) :=
  ∃ a d, sealLeg z f a d (aside z f) limit ∧ g = {f with items := a.tail, acts := d}

theorem end_frame (z : Bank) (i : ℕ) (s : List Bool) (tags : z.items = tag i s) (f : FreeSides) :
    let limit := occupied z f + (7*i+9)
    (leave z).cost = z.cost + (7*i+9) ∧
      ∃ g, endFrame z f g limit ∧ occupied (leave z) g ≤ limit := by
  intro limit
  obtain ⟨a,d,h,left,right⟩ := seal_leg z f i s tags (aside z f) limit (by
    simp only [limit,occupied,FreeSides.size,aside]
    omega)
  refine ⟨?_,{f with items := a.tail, acts := d},⟨a,d,h,rfl⟩,?_⟩
  all_goals
    simp only [limit,occupied,FreeSides.size,leave,tags,seal_eq,cells_length,tag_length,
      List.length_nil,List.length_tail,List.length_cons]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.append_row
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.end_frame
