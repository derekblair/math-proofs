import URMPostorderSigns
import URMPostorderFormat

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
variable {b : ℕ}

abbrev CompactImage (b : ℕ) :=
  (Bool × Bool) × (Address b → Address b → Fin (branches b) → Option (TokenWord b))
abbrev CompactLibrary (b : ℕ) := Kind b → CompactImage b

def compactStripe (k : Kind b) (u v : State b) :
    Job (Fin (branches b) → Option (TokenWord b)) :=
  let xs := seeds u v k
  ⟨padded (branches b) (xs.map tokenWord),
    seedVisits u v k * (1 + cutLimit b) + charge xs keyPrice⟩

def makeCompact (f : Address b → State b) (k : Kind b) : Job (CompactImage b) :=
  let z := tabulate (addressOrder b) fun i =>
    tabulate (addressOrder b) fun j => compactStripe k (f i) (f j)
  let mode := match seedMode k with
    | .start => (false,false)
    | .one => (false,true)
    | .two a => (true,a)
  ⟨(mode,z.out),z.trials⟩

/-- Build once at a given bag width. Neither the node count nor
the signed score width is a parameter of this computation. -/
def compactFactory (b : ℕ) : Job (Address b × CompactLibrary b) :=
  let keys := tabulate (addressOrder b) inspectAddress
  let banks := tabulate (kindOrder b) (makeCompact keys.out)
  let root := key (initial b)
  ⟨(locate root,banks.out),keyPrice root + keys.trials + banks.trials⟩

def widen (d w : ℕ) (z : Address b × CompactLibrary b) : Address b × Library b d w :=
  (z.1,fun k => ((z.2 k).1,fun i j l => ((z.2 k).2 i j l).map (expandWord d w)))

/-- Expansion preserves the order and multiplicity of all branches
and every padding position, even for a completely vacant stripe. -/
theorem widen_factory (b d w : ℕ) :
    widen d w (compactFactory b).out = (factory b d w).out := by
  refine Prod.ext rfl ?_
  funext k
  simp only [widen,compactFactory,factory,tabulate_out]
  refine Prod.ext rfl ?_
  funext i j l
  simp only [makeCompact,makeImage,tabulate_out,compactStripe,stripeJob,padded,
    ← List.getElem?_map,expand_seeds]

private theorem tabulate_trials {α β γ : Type} {n : ℕ} (e : α ≃ Fin n)
    (f : α → Job β) (g : α → Job γ) (h : ∀ i, (f i).trials = (g i).trials) :
    (tabulate e f).trials = (tabulate e g).trials := by
  simp only [tabulate,Vector.getElem_ofFn,h]

theorem compact_trials (b d w : ℕ) :
    (compactFactory b).trials = (factory b d w).trials := by
  simp only [compactFactory,factory]
  apply congrArg (Nat.add _)
  apply tabulate_trials
  intro k
  simp only [makeCompact,makeImage]
  apply tabulate_trials
  intro i
  apply tabulate_trials
  intro j
  rfl

def compactBits (b : ℕ) :=
  stateBits b + kinds b * (2 + 2^stateBits b * (2^stateBits b * (branches b * (stateBits b + 3))))

open URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Codec

def tokenCodec (b : ℕ) : Codec (Option (TokenWord b)) (stateBits b + 3) :=
  ((word (stateBits b)).both (flag.both flag)).optional

def compactCodec (b : ℕ) : Codec (Address b × CompactLibrary b) (compactBits b) :=
  (word (stateBits b)).both (byIndex (kindOrder b)
    ((flag.both flag).both (addressed (stateBits b) (addressed (stateBits b)
      (vector (branches b) (tokenCodec b))))))

def compactFile (b : ℕ) := (compactCodec b).write (compactFactory b).out

theorem compactFile_length (b : ℕ) : (compactFile b).length = compactBits b :=
  (compactCodec b).fixed _

/-- The same file serves every pair of dimensions, with no search
between reading the file and expanding it to the required lengths. -/
def readCompact (b d w : ℕ) (xs : List Bool) :=
  ((compactCodec b).read xs).map fun y => (widen d w y.1,y.2)

theorem readCompact_file (b d w : ℕ) (tail : List Bool) :
    readCompact b d w (compactFile b ++ tail) = some ((factory b d w).out,tail) := by
  simp only [readCompact,compactFile,Codec.roundtrip,Option.map_some,widen_factory]

theorem compactBits_le_header (b d w : ℕ) :
    compactBits b ≤ stateBits b + kinds b * bankBits b d w := by
  have nz : 1 ≤ (coeffBits b d + 1) * (d+1) :=
    Nat.succ_le_of_lt (by positivity)
  have small : stateBits b + 3 ≤ rowBits b d w := by unfold rowBits; omega
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ small)))))

theorem compactBits_le (b d w : ℕ) : compactBits b ≤ resident b d w :=
  (compactBits_le_header b d w).trans (Nat.le_add_right _ _)

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.compactFactory
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.widen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.widen_factory
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.compact_trials
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.tokenCodec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.compactCodec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.compactFile_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.readCompact_file
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.compactBits_le_header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.compactBits_le
