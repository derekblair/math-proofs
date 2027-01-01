import URMPostorderPath

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

open URMTreewidth

/-- Three unary lengths and ordered records. No decomposition, bag
width, slot numbers, node count, advice or auxiliary vertex list. -/
structure Packet where
  p : ℕ
  w : ℕ
  rows : List (GraphRecord p w)

namespace Packet

def pairs (g : Packet) := g.rows.map Prod.fst
def edges (g : Packet) := g.pairs.map fun r => s(r.1,r.2)

def bits (g : Packet) := unary g.p ++ unary g.w ++ unary g.rows.length ++
  (recordCodec g.p g.w).series g.rows

def read (xs : List Bool) : Option (Packet × List Bool) := do
  let (p,xs) ← getUnary xs
  let (w,xs) ← getUnary xs
  let (n,xs) ← getUnary xs
  let (rows,xs) ← (recordCodec p w).parse n xs
  some (⟨p,w,rows⟩,xs)

theorem read_bits (g : Packet) (tail : List Bool) : read (g.bits ++ tail) = some (g,tail) := by
  cases g
  simp only [bits,read,List.append_assoc,getUnary_eq,Option.bind_eq_bind,
    Option.bind_some,Codec.parse_series]

theorem size (g : Packet) :
    g.bits.length = g.p + g.w + g.rows.length + 3 + g.rows.length * recordBits g.p g.w := by
  simp only [bits,unary,List.length_append,List.length_replicate,List.length_cons,
    List.length_nil,Codec.series_length]
  omega

structure Exact (g : Packet) (G : SimpleGraph (BitVec g.p)) (a : Input (BitVec g.p)) : Prop where
  simple : g.edges.Nodup
  cover : (↑g.edges.toFinset : Set (Sym2 (BitVec g.p))) = G.edgeSet
  payload : ∀ r ∈ g.rows, r.2 = edgeInputs g.w a s(r.1.1,r.1.2)
  width : ∃ B : ℕ, Nat.log 2 g.rows.length + 1 + B ≤ g.w ∧
    ∀ e ∈ G.edgeSet, (a.weight e).natAbs ≤ 2^B

def source (g : Packet) : Source :=
  ⟨g.p,pathWidth g.pairs,g.w,edgePath g.pairs,g.rows⟩

variable {g : Packet} {G : SimpleGraph (BitVec g.p)} {a : Input (BitVec g.p)}

theorem Exact.valid (h : g.Exact G a) : Admissible g.source G a := by
  have ok := path_valid h.simple h.cover
  obtain ⟨B,le,bound⟩ := h.width
  refine admissible_of_bound (s := g.source) ok ?_ B ?_ ?_
  · intro (e : Sym2 (BitVec g.p)) he
    change e ∈ (edgePath g.pairs).introEdges at he
    rw [path_edges,List.mem_toFinset] at he
    obtain ⟨xy,hxy,rfl⟩ := List.mem_map.mp he
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hxy
    refine ⟨⟨r,mem,rfl⟩,?_⟩
    intro v hv eq
    exact (h.payload v hv).trans (congrArg (edgeInputs g.w a) eq)
  · intro e he
    apply bound
    rw [← ok.2.2]
    exact he
  · change Nat.log 2 (edgePath g.pairs).introEdges.card + 1 + B ≤ g.w
    rw [path_edges]
    change Nat.log 2 g.edges.toFinset.card + 1 + B ≤ g.w
    rw [List.toFinset_card_of_nodup h.simple,edges,List.length_map,pairs,List.length_map]
    exact le

/-- A direct encoder from any enumeration of the undirected edges.
Either orientation can be used independently at every position. -/
def encode {p : ℕ} (xs : List (BitVec p × BitVec p)) (a : Input (BitVec p)) (B : ℕ) : Packet :=
  let w := Nat.log 2 xs.length + 1 + B
  ⟨p,w,xs.map fun r => (r,edgeInputs w a s(r.1,r.2))⟩

theorem encode_exact {p : ℕ} (xs : List (BitVec p × BitVec p)) (a : Input (BitVec p))
    (B : ℕ) {G : SimpleGraph (BitVec p)} (hn : (xs.map fun r => s(r.1,r.2)).Nodup)
    (he : (↑(xs.map fun r => s(r.1,r.2)).toFinset : Set (Sym2 (BitVec p))) = G.edgeSet)
    (hw : ∀ e ∈ G.edgeSet, (a.weight e).natAbs ≤ 2^B) :
    (encode xs a B).Exact G a := by
  have eq : (encode xs a B).pairs = xs := by simp [pairs,encode,Function.comp_def]
  refine ⟨?_,?_,?_,B,by simp [encode],hw⟩
  · unfold edges; rw [eq]; exact hn
  · unfold edges; rw [eq]; exact he
  · intro r hr
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
    rfl

/-- Bound the length charged by the tree-taking evaluator directly
in the length of the graph-only packet. -/
theorem source_size (g : Packet) : (sourceBits g.source).length ≤ 40*g.bits.length^2 := by
  let i := g.bits.length
  have s := size g
  have p : g.p ≤ i := by unfold i; omega
  have n : g.rows.length ≤ i := by unfold i; omega
  have pos : 1 ≤ i := by unfold i; omega
  have pair : g.pairs.length = g.rows.length := List.length_map _
  have t := path_width_le g.pairs
  have d := path_nodes g.pairs
  have a : (edgePath g.pairs).nodeCount ≤ 6*i := by omega
  have b : 3+2*g.p ≤ 5*i := by omega
  have m := Nat.mul_le_mul a b
  rw [show 6*i*(5*i) = 30*i^2 by ring] at m
  have sq : i ≤ i^2 := by rw [sq]; exact le_mul_of_one_le_right (Nat.zero_le _) pos
  apply (source_le _).trans
  simp only [sourceLimit,source]
  change _ ≤ 40*i^2
  change i = _ at s
  omega

end Packet

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Packet.read_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Packet.size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Packet.Exact.valid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Packet.encode_exact
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Packet.source_size
