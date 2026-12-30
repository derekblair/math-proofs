import URMPostorderCodec

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMTreewidth
variable {p : ℕ}

/-- Preorder with a three-bit constructor tag. The arity determines how
many subtrees follow the zero, one or two vertex words. -/
def treeBits : NiceTD (BitVec p) → List Bool
  | .leaf => [false,false,false]
  | .introV v c => false :: false :: true :: ((Codec.word p).write v ++ treeBits c)
  | .forgetV v c => false :: true :: false :: ((Codec.word p).write v ++ treeBits c)
  | .introE u v c =>
    false :: true :: true :: ((Codec.word p).write u ++ (Codec.word p).write v ++ treeBits c)
  | .join l r => true :: false :: false :: (treeBits l ++ treeBits r)

/-- Fuel bounds recursion depth. A join parses the left subtree first and
starts the right subtree at the returned suffix, with the same depth budget. -/
def readTree (p : ℕ) : ℕ → List Bool → Option (NiceTD (BitVec p) × List Bool)
  | 0, _ => none
  | _n+1, false :: false :: false :: xs => some (.leaf,xs)
  | n+1, false :: false :: true :: xs =>
    ((Codec.word p).read xs).bind fun v =>
      (readTree p n v.2).map fun c => (.introV v.1 c.1,c.2)
  | n+1, false :: true :: false :: xs =>
    ((Codec.word p).read xs).bind fun v =>
      (readTree p n v.2).map fun c => (.forgetV v.1 c.1,c.2)
  | n+1, false :: true :: true :: xs =>
    ((Codec.word p).read xs).bind fun u =>
      ((Codec.word p).read u.2).bind fun v =>
        (readTree p n v.2).map fun c => (.introE u.1 v.1 c.1,c.2)
  | n+1, true :: false :: false :: xs =>
    (readTree p n xs).bind fun l =>
      (readTree p n l.2).map fun r => (.join l.1 r.1,r.2)
  | _n+1, _ => none

theorem readTree_bits (td : NiceTD (BitVec p)) {fuel : ℕ} (h : td.nodeCount ≤ fuel)
    (tail : List Bool) : readTree p fuel (treeBits td ++ tail) = some (td,tail) := by
  revert td h tail
  induction fuel with
  | zero =>
    intro td h _
    exact (not_le.mpr td.nodeCount_pos h).elim
  | succ n ih =>
    intro td h tail
    cases td with
    | leaf => rfl
    | introV v c | forgetV v c | introE u v c =>
      have sub : c.nodeCount ≤ n := Nat.le_of_succ_le_succ h
      simp only [treeBits,List.cons_append,List.append_assoc,readTree,Codec.roundtrip,
        Option.bind_some,ih c sub,Option.map_some]
    | join l r =>
      have sub : l.nodeCount + r.nodeCount ≤ n := Nat.le_of_succ_le_succ h
      have hl := (Nat.le_add_right _ _).trans sub
      have hr := (Nat.le_add_left _ _).trans sub
      simp only [treeBits,List.cons_append,List.append_assoc,readTree,ih l hl,ih r hr,
        Option.bind_some,Option.map_some]

theorem treeBits_le (td : NiceTD (BitVec p)) :
    (treeBits td).length ≤ td.nodeCount * (3+2*p) := by
  induction td <;> simp only [treeBits,NiceTD.nodeCount,List.length_cons,List.length_nil,
    List.length_append,Codec.fixed,add_mul,one_mul] <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.treeBits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.readTree
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.readTree_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.treeBits_le
