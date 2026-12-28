import URMSieveRead

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (cells)
open Routing

/-- Expose a pause just after the next selector pop. The two
arguments of nextField are exactly those used by the full scan. -/
theorem continue_eq (ks : List Bool) (a : Bool) (bs f : List Bool) (u : Reader) :
    readFields ⟨ks ++ (a::bs),f⟩ u =
      let z := pullFields ks f u
      readFields ⟨bs,a::z.1⟩ (nextField a z.2) := by
  induction ks generalizing f u with
  | nil => rfl
  | cons b ks ih => exact ih (b::f) (nextField b u)

/-- After any valid prefix of the selector and residue, pause
anywhere in the next paired pass. Count the selector, residue,
accumulator and temporary head, including all stale bits. The
tail t can contain the next field and any later fields. -/
theorem prefix_room {m : ℕ} (k : Bus (m+1)) (x : Bus (width m)) (j : ℕ)
    (ok : j ≤ m+1) (a : Bool) (bs t f g h r : List Bool) (p i : ℕ) :
    let ks := region (paddedBits k) 0 j
    let xs := region (paddedBits x) 0 ((m+1)*j)
    let z := pullFields ks f ⟨⟨List.ofFn (zero (m+1)),g⟩,⟨xs ++ t,h⟩,r,p⟩
    let s := Shuttle.start z.2.acc z.2.tape z.2.spare false
    cells ⟨bs,a::z.1⟩ + Shuttle.size (Shuttle.after (.joint true a) i s) ≤
      cells ⟨ks ++ (a::bs),f⟩ + cells ⟨xs ++ t,h⟩ + (m+1+g.length) + max r.length (m+1) := by
  obtain ⟨b,bound,eq⟩ := pull_prefix k x j ok t f g h r p
  simp only [eq]
  refine (Nat.add_le_add_left (Shuttle.room (.joint true a) _ _ _ false i) _).trans ?_
  simp only [cells,List.length_append,List.length_reverse,List.length_ofFn,List.length_cons]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.continue_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.prefix_room
