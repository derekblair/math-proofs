import URMHandoffSample
import URMHandoffRoot
import URMFusedInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
open Returns Linker Linker.Producer Dense
variable {w h n m k : ℕ}

def seal (t : ℕ) (z : IndexTape.Store w h n m) : Output (Catalog w h n m) × ℕ :=
  let q := IndexTape.query t
  let x := findRoot w h n m q.value z.bits
  let y := relocate z.buf.clock x.1.value
  (⟨⟨⟨z.buf.length,z.buf.code,y.value⟩,z.buf.tags⟩,
    (z.buf.gates+y.gates)+(q.gates+x.1.gates)⟩,x.2)

theorem seal_eq (t : ℕ) (z : IndexTape.Store w h n m) :
    seal t z = IndexTape.seal t (display z).value := by
  simp only [seal,findRoot_eq,IndexTape.seal,display]

def root (buf : Buffer w h n m) : MachineBits w h n m → IndexTape.Store w h n m × ℕ × List Bool
  | (.done z _ _ _ _ a,f) => (z,a.extra,f)
  | _ => (⟨buf,[false],0,0⟩,0,[])

theorem root_eq (buf : Buffer w h n m) (v : MachineBits w h n m) (s : List Bool) :
    (display (root buf v).1,(root buf v).2) =
      ((IndexTape.result s buf (project v)).1.value.value,(IndexTape.result s buf (project v)).2) := by
  obtain ⟨state,f⟩ := v
  cases state <;> simp only [root,display,project,IndexTape.result,IndexTape.drain]

def link (t N g m : ℕ) (ps : List (Bus (k+1) × Bus (k+1)))
    (ds : List (PairData ((k+1)+(k+1)) n)) (s : List Bool) : IndexTape.Linked m × ℕ :=
  let buf := emptyBuffer ((k+1)+(k+1)) (Selector.addrWidth N (t+1)) n m
  let a := sample (t+1) (2*N) (boot buf s)
  let r := root buf a.1.1.1
  let p := seal t r.1
  let z := layoutWith g ps ds p.1.value
  (⟨(⟨z.value,(p.1.gates+r.1.gates)+z.gates⟩,r.2),a.1.1.2,a.1.2,p.2⟩,a.2)

theorem link_eq (t N g m : ℕ) (ps : List (Bus (k+1) × Bus (k+1)))
    (ds : List (PairData ((k+1)+(k+1)) n)) (s : List Bool) :
    link t N g m ps ds s = Fused.link t N g m ps ds s := by
  let buf := emptyBuffer ((k+1)+(k+1)) (Selector.addrWidth N (t+1)) n m
  let a := sample (t+1) (2*N) (boot buf s)
  have out := root_eq buf a.1.1.1 s
  have eq := sample_eq (t+1) (2*N) (boot buf s)
  rw [boot_eq] at eq
  have val := congrArg Prod.fst out
  have extra := congrArg Prod.snd out
  have gates := congrArg Output.gates val
  dsimp only [a,buf,display] at gates
  dsimp only [a,buf] at val extra eq
  simp only [link,seal_eq,Fused.link,Fused.execute,← eq,report,val,extra,gates]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.seal_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.root_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.link_eq
