import URMHeaderFiles

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open URMTreewidth Linker Dense Linker.Allocation
open KeyBits (tag tag_length)

/-- The final stop of the outline turn attains this bound. All
split and fork scratch heads remain allocated. The extra register
allowance is separate from this exact count of tape cells. -/
theorem setup_peak (t q : ℕ) (c : NiceTD (Bus (Nat.log 2 q+1))) (tail f h u g : List Bool) :
    let d := Nat.log 2 q+1
    let r := Linker.Allocation.blank (t+1) d
    let xs := treeBits c ++ tail
    let y := (translate c r).bits.length
    let P := Preorder.width (t+1) d
    let cap := y + tail.length + max ((treeBits c).length + (t+1+(q+1+f.length))) y +
      max g.length (Preorder.pending c * P) + P + other t q h u
    let z := files t c.nodeCount q xs f h u g
    Clocks t q xs f h u g ∧ reserved t q xs f h u g ≤ cap ∧
      (∀ i j, z i j ≤ cap) ∧ z c.nodeCount (2*y+1) = cap := by
  intro d r xs y P cap z
  let w := (tag t []).reverse ++ spent t q xs f h u
  have len : w.length = t+1+(q+1+f.length) := by
    simp only [w,List.length_append,List.length_reverse,tag_length,List.length_nil,add_zero,
      spent_length]
  obtain ⟨le,eq⟩ := Preorder.file_peak c r tail w g
  have same : Preorder.limit c r tail w g + P + other t q h u = cap := by
    unfold Preorder.limit
    rw [len]
  have atPause (i j : ℕ) :
      z i j = Preorder.observe r c.nodeCount ⟨xs,w⟩ g i j + other t q h u := by
    unfold z files
    rw [source_eq]
  have bound (i j : ℕ) : z i j ≤ cap := by
    rw [atPause,← same]
    exact Nat.add_le_add_right (le i j) _
  refine ⟨clocks_eq t q xs f h u g,(base_le t c.nodeCount q xs f h u g).trans
    (bound _ _),bound,?_⟩
  rw [atPause]
  exact (congrArg (· + other t q h u) eq).trans same

theorem files_le {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
    {G : SimpleGraph V} (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f h u g : List Bool) (i j : ℕ) :
    let xs := namedInput B td a Q D
    let q := Fintype.card V
    let d := vertexLog V+1
    files t td.nodeCount q xs f h u g i j + Preorder.registers (t+1) d ≤
      xs.length + 4*(t+1) + 6*(q+1) + 2*overheadCost t td +
        Preorder.files (t+1) d td.nodeCount + f.length+h.length+u.length+g.length := by
  intro xs q d
  let w := (tag t []).reverse ++ spent t q xs f h u
  have len : w.length = t+1+(q+1+f.length) := by
    simp only [w,List.length_append,List.length_reverse,tag_length,List.length_nil,add_zero,
      spent_length]
  have le := Preorder.observe_named valid B a Q D w g i j
  have k := kept_le q h u
  unfold files other
  rw [source_eq]
  change Preorder.observe (Linker.Allocation.blank (t+1) d) td.nodeCount ⟨xs,w⟩ g i j +
    (3*(t+1)+kept q h u) + Preorder.registers (t+1) d ≤ _
  dsimp only [d,xs] at *
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.setup_peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.files_le
