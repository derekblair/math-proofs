import URMAllocationStampSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp
open URMTreewidth Dense
open Forest.Stream.Returns (Head)
variable {b d : ℕ}

theorem safe_tree (c : NiceTD (Bus d)) (r : Bank b d) (h : Head) :
    Safe b h (writeTree c r h).dest := by
  induction c generalizing r h with
  | leaf => exact safe_send b [false,false] ⟨h,0⟩
  | introV x c ih =>
    let i := (seek (matchesWord r x)).value
    let u := (storeWord r i (false,zero d)).value
    let w := writeTree c u h
    exact safe_chain (safe_chain (ih u h) (safe_address i w))
      (safe_send b [true,false,false] (address i w))
  | forgetV x c ih =>
    let i := (seek (unused r)).value
    let u := (storeWord r i (true,x)).value
    let w := writeTree c u h
    exact safe_chain (safe_chain (ih u h) (safe_address i w))
      (safe_send b [true,false,true] (address i w))
  | introE x z c ih =>
    let i := (seek (matchesWord r x)).value
    let j := (seek (matchesWord r z)).value
    let u := send (List.ofFn z) (writeTree c r h)
    let w := send (List.ofFn x) u
    have left := safe_chain (ih r h) (safe_send b (List.ofFn z) (writeTree c r h))
    have both := safe_chain left (safe_send b (List.ofFn x) u)
    have tags := safe_chain (safe_address j w) (safe_address i (address j w))
    exact safe_chain (safe_chain both tags) (safe_send b [true,true] (address i (address j w)))
  | join l c il ic =>
    let right := writeTree c r h
    exact safe_chain (safe_chain (ic r h) (il r right.dest))
      (safe_send b [false,true] (writeTree l r right.dest))

theorem fits_tree (c : NiceTD (Bus d)) (r : Bank b d) (h : Head) :
    Fits b (h.live.length + max h.free.length (translate c r).bits.length + b)
      h (writeTree c r h).dest := by
  apply (safe_tree c r h).2
  exact Nat.add_le_add_right (writeTree_space c r h).le _

theorem fits_root {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
    {G : SimpleGraph V} (valid : td.RootValid G t) :
    let r := blank (t+1) (vertexLog V+1)
    Fits (t+1) (overheadCost t td + (t+1)) ⟨[],[]⟩ (writeTree (named td) r ⟨[],[]⟩).dest := by
  intro r
  apply (safe_tree _ _ _).2
  have h := writeTree_space (named td) r ⟨[],[]⟩
  unfold r at h ⊢
  simp only [translate_root valid,List.length_nil] at h
  unfold extent overheadCost
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp.safe_tree
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp.fits_tree
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp.fits_root
