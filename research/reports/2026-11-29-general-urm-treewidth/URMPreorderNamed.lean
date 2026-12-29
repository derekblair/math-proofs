import URMPreorderFile
import URMGrowthUniform

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder
open URMTreewidth Dense Producer Growth

/-- Simultaneous reserve for all pending frames, the active head
and the typed registers. -/
def files (b d n : ℕ) := n*width b d + width b d + registers b d

theorem files_poly : PolyCost (fun p => files p.b p.v p.N) := by
  have sw := slotsPoly.times ((fixed 1).add wordPoly)
  have reg := (((fixed 3).times sw).add ((fixed 2).times slotsPoly)).add
    ((fixed 2).times wordPoly)
  simp only [files,registers,width,Routing.spanBits_eq]
  exact ((nodesPoly.times sw).add sw).add reg

theorem uniform_files :
    ∃ k : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] (t B : ℕ) (td : NiceTD V)
      (a : Input V) (Q D : Finset (Sym2 V)),
      files (t+1) (vertexLog V+1) td.nodeCount ≤
        ceiling k t ((namedInput B td a Q D).length+B+2) := by
  obtain ⟨k,h⟩ := files_poly.lift
  refine ⟨k,?_⟩
  intro V ord fin t B td a Q D
  exact (h (dims t B td)).trans (absorb k t _ _ (size_bound t B td a Q D))

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

def increment (t : ℕ) (td : NiceTD V) :=
  let c := named td
  let d := vertexLog V+1
  let z := translate c (blank (t+1) d)
  (treeBits c).length + td.nodeCount + 3*z.probes + 6*z.bits.length + Stamp.calls c +
    5*(joins c * width (t+1) d) + 1 + traffic (t+1) d td.nodeCount

theorem deliver_named (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f g : List Bool) :
    deliver (blank (t+1) (vertexLog V+1)) td.nodeCount ⟨namedInput B td a Q D,f⟩ g =
      (input t B td a Q D,overheadCost t td+increment t td) := by
  let n := Nat.log 2 td.introEdges.card+1+B
  have h := deliver_eq (named td) (blank (t+1) (vertexLog V+1)) (denseBits n a Q D) f g
  rw [named_nodes] at h
  refine h.trans ?_
  simp only [input,n,bill,increment,overheadCost,named_nodes,translate_gates,translate_root valid]
  congr 1 <;> omega

theorem increment_le (valid : td.RootValid G t) :
    increment t td ≤ 7*overheadCost t td + td.nodeCount +
      10*files (t+1) (vertexLog V+1) td.nodeCount + 1 := by
  have h := Nat.mul_le_mul_right (width (t+1) (vertexLog V+1)) (pending_le (named td)).2
  rw [named_nodes] at h
  have calls := Stamp.calls_le (named td) (blank (t+1) (vertexLog V+1))
  simp only [increment,overheadCost,traffic,files,translate_root valid] at calls ⊢
  omega

theorem observe_named (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f g : List Bool) (i j : ℕ) :
    let xs := namedInput B td a Q D
    let d := vertexLog V+1
    observe (blank (t+1) d) td.nodeCount ⟨xs,f⟩ g i j + registers (t+1) d ≤
      xs.length + f.length + g.length + 2*overheadCost t td + files (t+1) d td.nodeCount := by
  let n := Nat.log 2 td.introEdges.card+1+B
  have h := bound (named td) (blank (t+1) (vertexLog V+1)) (denseBits n a Q D) f g i j
  simp only [observe_eq,files,overheadCost,named_nodes,translate_root valid,namedInput,n] at h ⊢
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.files_poly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.uniform_files
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.deliver_named
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.increment_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.observe_named
