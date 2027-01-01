import URMForestRounds
import URMForestReadFrame

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset
variable {v m d : ℕ}

/-- The tree and log in the correctness argument are existentially
quantified in Prop. Every data field comes from the output wires. -/
def decodeFrame (hv : v < 2^d) (z : Frame v m d) (ok : ∃ t, z = frameOf d t) :
    SmallTree v m := by
  have fit : ∀ q, number d (z.ends q) < v := by
    obtain ⟨t,eq⟩ := ok
    exact frame_fit hv t z eq
  refine ⟨readMask z.vertices,readMask z.edges,readEnds z fit,?_,?_⟩
  · obtain ⟨t,eq⟩ := ok
    exact (readFrame hv t z eq).inside
  · obtain ⟨t,eq⟩ := ok
    exact (readFrame hv t z eq).bridge

theorem decodeFrame_eq (hv : v < 2^d) (z : Frame v m d) (ok : ∃ t, z = frameOf d t)
    (t : SmallTree v m) (eq : z = frameOf d t) : decodeFrame hv z ok = t :=
  readFrame_eq hv t z eq

/-- The pass wire fans out to all vertices. Every occurrence needs
one AND with its own retained bit, including on rejection. -/
def startFrame (v : ℕ) (p : Port m → Bus d) (a : Bus m) (pass : Bool) :
    Output (Frame v m d) :=
  ⟨⟨fun _ => pass,fun i => pass && a i,p⟩,m⟩

def compressMask (T : Bus v) (p : Port m → Bus d) (s : Fin m → Bus (d+1))
    (a : Bus m) (pass : Bool) : Output (Frame v m d) :=
  let start := startFrame v p a pass
  let z := compressRounds T s v start.value
  ⟨z.value,start.gates+z.gates⟩

def compressionPrice (v m d : ℕ) := m + (v*commandPrice v m d + replayPrice v m d)

theorem compressMask_gates (T : Bus v) (p : Port m → Bus d) (s : Fin m → Bus (d+1))
    (a : Bus m) (pass : Bool) :
    (compressMask T p s a pass).gates = compressionPrice v m d := by
  simp only [compressMask,compressRounds_gates,startFrame,compressionPrice,replayPrice,Nat.mul_add]

/-- The factored manuscript price, with initialization outside the
round loop. The final summand is the cost of applying the commands. -/
theorem compressionPrice_formula (v m d : ℕ) :
    compressionPrice v m d =
      m + v*(v*(m*(4*d+4+(6*d+1+5*(d+1)))+6*(d+1)+3) +
        (v+m)*(1+3*d) + m*(4*d+5) + m*(m*(6*(d+1)+3)+2)) +
      v*((v+m)*(2*d+4) + 6*m*d + (5*d+1) + 2*m*(5*d+2)) := by
  unfold compressionPrice commandPrice vertexPrice eligiblePrice edgeNamePrice strongestPrice
    unbeatenPrice touchPrice firstPrice replayPrice editPrice belowPrice
  ring

theorem compressionPrice_mono {v' m' : ℕ} (hv : v ≤ v') (hm : m ≤ m') (d : ℕ) :
    compressionPrice v m d ≤ compressionPrice v' m' d := by
  unfold compressionPrice commandPrice vertexPrice eligiblePrice edgeNamePrice strongestPrice
    unbeatenPrice touchPrice firstPrice replayPrice editPrice belowPrice
  gcongr

theorem maskBits_read (a : Bus m) : maskBits (readMask a) = a := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [maskBits,readMask,decide_eq_true_eq,mem_filter,mem_univ,true_and]

theorem startFrame_pass (d : ℕ) (a : Bus m) (g : SmallTree v m)
    (all : g.vertices = univ) (edges : g.edges = readMask a) :
    (startFrame v (endWords d g.ends) a true).value = frameOf d g := by
  have full : maskBits (univ : Finset (Fin v)) = fun _ => true := by
    funext i
    exact decide_eq_true (mem_univ i)
  simp only [startFrame,frameOf,all,edges,maskBits_read,full,Bool.true_and]

theorem compressMask_pass (hv : v < 2^d) (hm : m < 2^d) (w : Fin m → Weight)
    (hw : ∀ i, (ofLex (w i)).1 < 2^d) (T : Finset (Fin v)) (a : Bus m)
    (g : SmallTree v m) (all : g.vertices = univ) (edges : g.edges = readMask a)
    {l : Steps v m} {t : SmallTree v m} (tr : Trace w T g l t) :
    (compressMask (maskBits T) (endWords d g.ends) (fun i => word d (w i)) a true).value =
      frameOf d t := by
  simp only [compressMask,startFrame_pass d a g all edges,compressRounds_trace hv hm hw tr]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.decodeFrame_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.compressMask_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.compressionPrice_formula
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.compressionPrice_mono
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.maskBits_read
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.startFrame_pass
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.compressMask_pass
