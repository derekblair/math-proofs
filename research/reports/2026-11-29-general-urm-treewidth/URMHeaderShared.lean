import URMHeaderHandoffNamed

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open URMTreewidth Dense Linker Linker.Producer Linker.Allocation
open Sequential.Serial.Ribbon
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

/-- Everything retained from setup except the restored vertex word
and the source containing the dense suffix. Include spent cells. -/
def backing (t : ℕ) (td : NiceTD V) (u g : List Bool) :=
  let v := vertexLog V+1
  let y := (outlineBits (root t td)).length
  let p := Preorder.width (t+1) v
  y + max g.length (Preorder.pending (Allocation.named td)*p) + p +
    3*(t+1) + max u.length v + 3*v

/-- Split the attained setup maximum into the two actual handoff
heads and the part of storage which stays out of the bank. -/
theorem shared_setup (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f h u g : List Bool) :
    let q := Fintype.card V
    let xs := namedInput B td a Q D
    let ds := denseBits (Nat.log 2 td.introEdges.card+1+B) a Q D
    let y := outlineBits (root t td)
    let w := (start (pack t q xs f) h u).2.1
    let old := oldSide y (vacantInput t B td a Q D f h u)
    let obs := files t td.nodeCount q xs f h u g
    let A := obs td.nodeCount (2*y.length+1)
    (∀ i j, obs i j ≤ A) ∧ A = backing t td u g + Spindle.cells w + (ds.length+old.length) := by
  intro q xs ds y w old obs A
  have result := setup_peak t q (Allocation.named td) ds f h u g
  have tr : (translate (Allocation.named td) (Allocation.blank (t+1) (Nat.log 2 q+1))).bits = y :=
    translate_root valid
  have word : Spindle.cells w = max (max h.length (q/2+1)) (Nat.log 2 q+1) :=
    (convert_eq q (KeyBits.tag t xs) f h u).2.2.2.2.2.1
  obtain ⟨_,_,le,eq⟩ := result
  rw [Allocation.named_nodes] at le eq
  rw [tr] at le eq
  constructor
  · intro i j
    exact (le i j).trans eq.ge
  · have size := oldSide_length y (vacantInput t B td a Q D f h u)
    rw [vacant_length] at size
    change old.length = _ at size
    refine eq.trans ?_
    rw [word,size]
    simp only [other,kept,backing,y,q,vertexLog]
    <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.backing
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.shared_setup
