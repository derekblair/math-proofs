import URMAllocationTree

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation
open URMTreewidth Dense Producer Finset

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {G : SimpleGraph V}

/-- The input names are exactly the dense vertex codes. Neither
bags nor the arbitrary values of f outside the bag appear. -/
def named : NiceTD V → NiceTD (Bus (vertexLog V+1))
  | .leaf => .leaf
  | .introV v c => .introV ((vertexCode V).bits v) (named c)
  | .forgetV v c => .forgetV ((vertexCode V).bits v) (named c)
  | .introE u v c => .introE ((vertexCode V).bits u) ((vertexCode V).bits v) (named c)
  | .join l r => .join (named l) (named r)

theorem named_nodes (td : NiceTD V) : (named td).nodeCount = td.nodeCount := by
  induction td <;> simp_all only [named,NiceTD.nodeCount]

theorem translate_bits {td : NiceTD V} (valid : td.SubtreeValid G t)
    (f : V → Fin (t+1)) (r : Bank (t+1) (vertexLog V+1))
    (h : Tracks (vertexCode V) td.bag f r) :
    (translate (named td) r).bits = outlineBits (outline td f) := by
  induction td generalizing f r with
  | leaf => rfl
  | introV v c ih =>
    change Tracks (vertexCode V) (insert v c.bag) f r at h
    have fresh : v ∉ c.bag := fun hv => valid.1 (NiceTD.bag_subset_allVerts c hv)
    have find := h.locate (mem_insert_self v c.bag)
    have sub := ih valid.2.2 _ _ (h.clear fresh)
    simp only [named,translate,find,put_hot,sub,outline,outlineBits]
  | forgetV v c ih =>
    change Tracks (vertexCode V) (c.bag.erase v) f r at h
    have small : (c.bag.erase v).card < t+1 := by
      have le := NiceTD.bag_card_le valid.2
      rw [card_erase_of_mem valid.1]
      omega
    have sub := ih valid.2 _ _ (h.fill valid.1 small)
    have here : Program.restore (c.bag.erase v) f v v = vacant (c.bag.erase v) f := by
      simp [Program.restore]
    simp only [named,translate,h.vacancy small,put_hot,sub,outline,here,outlineBits]
  | introE u v c ih =>
    change Tracks (vertexCode V) c.bag f r at h
    have sub := ih valid.2.2.2.2 f r h
    simp only [named,translate,h.locate valid.2.1,h.locate valid.2.2.1,put_hot,
      sub,outline,outlineBits,twoWords]
  | join l c il ic =>
    change Tracks (vertexCode V) l.bag f r at h
    have other : Tracks (vertexCode V) c.bag f r := by rw [← valid.1]; exact h
    have left := il valid.2.2.2.1 f r h
    have right := ic valid.2.2.2.2 f r other
    simp only [named,translate,left,right,outline,outlineBits]

theorem translate_root {td : NiceTD V} (valid : td.RootValid G t) :
    (translate (named td) (blank (t+1) (vertexLog V+1))).bits =
      outlineBits (root t td) := by
  refine translate_bits valid.1 (fun _ => 0) _ ?_
  rw [valid.2.1]
  exact blank_tracks _ _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.named_nodes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.translate_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.translate_root
