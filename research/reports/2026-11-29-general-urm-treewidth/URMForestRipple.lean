import URMForestReadout
import URMPostorderGraphRipplePacket

/-!
On the actual numbered forest grid, split every successful lookup into
its key and the two summands. In particular no arithmetic is needed
inside the callback to apply the local zero weight at a join.
-/
set_option autoImplicit false
namespace URMForestLift.Reduction.Summary.Bits.Program.Ordered.Ripple
open URMChoice URMBitRun URMBitRun.Graph URMBitRun.Trial URMBitRun.Graph.Script
open ForestKey (Key)
variable {p w t R : ℕ} {es : List (URMBitRun.Graph.Row p w)}

abbrev Pair (t R : ℕ) := Key (t+1) × BitVec R × BitVec R

def rows (R : ℕ) : Cmd t → Word → Word → List (Pair t R)
  | .leaf,_,_ => (alg R t).start.map fun z => (z.1,0,z.2)
  | .one u,x,_ =>
    match Ordinal.decode (ForestKey.format (t+1) R) x with
    | some l => ((alg R t).unary u l.1).map fun z => (z.1,l.2,z.2)
    | none => []
  | .join,x,y =>
    match Ordinal.decode (ForestKey.format (t+1) R) x,
        Ordinal.decode (ForestKey.format (t+1) R) y with
    | some l,some r => ((alg R t).join l.1 r.1).map fun z => (z.1,l.2,r.2)
    | _,_ => []

theorem zero (x y : Key (t+1)) (z : Key (t+1) × BitVec R) (h : z ∈ (alg R t).join x y) :
    z.2 = 0 := by
  change z ∈ (limit R (join (unpack x) (unpack y))).val at h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take h)
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hv
  simp [encode,Scores.project,finish]

def add (z : Pair t R) := (z.1,z.2.1+z.2.2)

theorem ordered (R : ℕ) (c : Cmd t) (x y : Word) :
    (rows R c x y).map add =
      Ordinal.entries (ForestKey.format (t+1) R) (alg R t) c x y := by
  cases c with
  | leaf =>
    simp only [rows,Ordinal.entries,List.map_map,Function.comp_def,add,zero_add]
    exact List.map_id _
  | one u =>
    rw [rows,Ordinal.entries]
    cases Ordinal.decode (ForestKey.format (t+1) R) x with
    | none => rfl
    | some l =>
      simp only [List.map_map,Function.comp_def,add,Option.map_some,Option.getD_some,
        Typed.single,Typed.scale,alg,ForestTrial.alg]
  | join =>
    rw [rows,Ordinal.entries]
    cases Ordinal.decode (ForestKey.format (t+1) R) x with
    | none => rfl
    | some l =>
      cases Ordinal.decode (ForestKey.format (t+1) R) y with
      | none => rfl
      | some r =>
        simp only [Typed.pair,Typed.scale,List.map_map,Function.comp_def,add]
        apply List.map_congr_left
        intro z hz
        change (z.1,l.2+r.2) = (z.1,l.2+(r.2+z.2))
        rw [zero _ _ _ hz,add_zero]

def raw (R t : ℕ) : Keyed.Branch t (Width.key (t+1)) :=
  fun c x y i => (rows R c x y)[i]?.map fun z =>
    (ForestKey.put z.1,word z.2.1 ++ word z.2.2)

theorem atIndex (R : ℕ) (c : Cmd t) (x y : Word) (i : ℕ) :
    Operands.Paired R (raw R t c x y i) (ForestTrial.branch (rules R t) c x y i) := by
  unfold raw ForestTrial.branch Ordinal.branch
  erw [← ordered R c x y,List.getElem?_map]
  cases (rows R c x y)[i]? with
  | none => exact .inl ⟨rfl,rfl⟩
  | some z =>
    refine .inr ⟨_,z.2.1,z.2.2,rfl,?_⟩
    simp [Typed.encode,ForestKey.codec,Bitmap.pad,add]

theorem candidate (R : ℕ) (e : Env t) (u : Word) :
    Operands.Paired R (Uniform.candidate (raw R t) e u)
      (Uniform.candidate (ForestTrial.branch (rules R t)) e u) := by
  simp only [Uniform.candidate,grid,atRow]
  let H := 2^Width.proposal (t+1)
  let M := 2^Width.key (t+1) * H
  generalize (args e).1[Trial.value u / M]? = a
  generalize (args e).2.1[Trial.value u % M / H]? = b
  cases a with
  | none => exact .inl ⟨rfl,rfl⟩
  | some l =>
    cases b with
    | none => exact .inl ⟨rfl,rfl⟩
    | some r => exact atIndex R _ l r _

def step (R : ℕ) := ZeroProbe.step (Handoff.run Pending.writer
  (Commit.handle (Dispatch.route (RippleWorker.worker (Uniform.compile (raw R))))))

theorem run {A : Type} [CommRing A] (X : A) (h : Simple.Promise es) (tail : Word) :
    let R := PacketReply.field es
    let out := ForestTrial.output (rules R (width es)) (tree es)
    let z : RipplePacket.State := .emit tail.reverse (Readout.finish [] out)
    Bitmap.unpack R out = (solve X (instructions (PacketGraph.input es)
      (width es) (PacketGraph.td (tree es)))).map Prod.fst ∧ out.length = R+1 ∧
    ∃ n, n ≤ RipplePacket.time es tail ∧
      Span (step R) RipplePacket.cells (RipplePacket.peak es tail)
        (.play ⟨Setup.input es tail,0,0⟩) n z ∧ step R z = none := by
  let R := PacketReply.field es
  have pos : 0 < R := by unfold R PacketReply.field Ruler.width; omega
  have lim := ForestTrial.limited (rules R (width es))
  have r := ZeroProbe.execute Pending.writer es tail (Pending.produces es tail) lim
    (RippleWorker.computes pos lim (Uniform.compiled (raw R) (width es))
      (candidate R) w (tree es).nodes (Tape.file (tree es)).length)
  dsimp only at r
  erw [ForestTrial.answer (rules R (width es)) (tree es)] at r
  exact ⟨result X h,r⟩

end URMForestLift.Reduction.Summary.Bits.Program.Ordered.Ripple
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.Ripple.zero
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.Ripple.ordered
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.Ripple.atIndex
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.Ripple.candidate
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.Ripple.run
