import URMPostorderTreeBits
import URMPostorderFormat

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMTreewidth

def unary (n : ℕ) := List.replicate n true ++ [false]

def getUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: xs => some (0,xs)
  | true :: xs => (getUnary xs).map fun z => (z.1+1,z.2)

theorem getUnary_eq (n : ℕ) (tail : List Bool) :
    getUnary (unary n ++ tail) = some (n,tail) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold unary at *
    rw [List.replicate_succ,List.cons_append,List.cons_append,getUnary,ih]
    rfl

/-- The wire format supplies its own dimensions. The decomposition is
a certificate supplied with the graph, not computed by the parser. -/
structure Source where
  p : ℕ
  t : ℕ
  w : ℕ
  td : NiceTD (BitVec p)
  rows : List (GraphRecord p w)

def sourceBits (s : Source) :=
  unary s.p ++ unary s.t ++ unary s.w ++ unary s.td.nodeCount ++ unary s.rows.length ++
    treeBits s.td ++ (recordCodec s.p s.w).series s.rows

def readSource (xs : List Bool) : Option (Source × List Bool) := do
  let (p,xs) ← getUnary xs
  let (t,xs) ← getUnary xs
  let (w,xs) ← getUnary xs
  let (d,xs) ← getUnary xs
  let (n,xs) ← getUnary xs
  let (td,xs) ← readTree p d xs
  let (rows,xs) ← (recordCodec p w).parse n xs
  if td.nodeCount = d then some (⟨p,t,w,td,rows⟩,xs) else none

theorem readSource_bits (s : Source) (tail : List Bool) :
    readSource (sourceBits s ++ tail) = some (s,tail) := by
  cases s with
  | mk p t w td rows =>
    simp only [sourceBits,readSource,List.append_assoc,getUnary_eq,Option.bind_eq_bind,
      Option.bind_some,readTree_bits td le_rfl,Codec.parse_series,ite_true]

def sourceLimit (p t d w n : ℕ) :=
  p+t+w+d+n+5 + d*(3+2*p) + n*recordBits p w

theorem source_le (s : Source) :
    (sourceBits s).length ≤ sourceLimit s.p s.t s.td.nodeCount s.w s.rows.length := by
  have h := treeBits_le s.td
  simp only [sourceBits,unary,List.length_append,List.length_replicate,List.length_cons,
    List.length_nil,Codec.series_length,sourceLimit]
  omega

theorem source_lower (s : Source) :
    s.p + s.t + s.w + s.td.nodeCount + s.rows.length + 5 ≤ (sourceBits s).length := by
  simp only [sourceBits,unary,List.length_append,List.length_replicate,List.length_cons,
    List.length_nil]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.getUnary_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.readSource_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.source_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.source_lower
