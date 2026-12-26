import URMIncSource

namespace URMForestLift.Reduction.Numbering
open Finset Summary.Bits
variable {V : Type} {b n : ℕ}

/-- Extend the old decoder only over the image of the move. The old
bag slot is outside this image even when its owner remains private. -/
def movedSlots (x : Fin b) (read : Vertex b n → Option V) (z : RowJoin.V b n 1) :=
  if Forget.move x (Forget.undo x z) = z then read (Forget.undo x z) else none

theorem moved_read (x : Fin b) (read : Vertex b n → Option V) (v : Vertex b n) :
    movedSlots x read (Forget.move x v) = read v := by
  rw [movedSlots,Forget.undo_move,if_pos rfl]

theorem moved_inj (x : Fin b) {read : Vertex b n → Option V} (inj : PartialInjection read) :
    PartialInjection (movedSlots x read) := by
  intro i j v a d
  unfold movedSlots at a d
  split at a
  · rename_i hi
    split at d
    · rename_i hj
      exact hi.symm.trans ((congrArg (Forget.move x) (inj _ _ v a d)).trans hj)
    · contradiction
  · contradiction

theorem moved_bag (x : Fin b) (read : Vertex b n → Option V) (i : Fin b) :
    movedSlots x read (RowJoin.embed b n 1 (.inl i)) =
      if i = x then none else read (.inl i) := by
  by_cases h : i = x
  · subst i
    have off : Forget.move x (.inl x : Vertex b n) ≠ RowJoin.embed b n 1 (.inl x) := by
      rw [Forget.move,if_pos rfl]
      exact (RowJoin.embed b n 1).injective.ne (by intro e; cases e)
    have back : Forget.undo x (RowJoin.embed b n 1 (.inl x)) = .inl x := by
      simp [Forget.undo]
    rw [movedSlots,back,if_neg off,if_pos rfl]
  · have eq : Forget.move x (.inl i : Vertex b n) = RowJoin.embed b n 1 (.inl i) :=
      if_neg h
    rw [if_neg h,← eq,moved_read]

end URMForestLift.Reduction.Numbering

namespace URMForestLift.Reduction.Graph
open Finset Summary.Bits Numbering URMTreewidth
variable {V : Type} [LinearOrder V] [Fintype V] [LinearOrder (Sym2 V)] {t n m : ℕ}
    {f g : V → Fin (t+1)} {M : Finset (Sym2 V)} {td : NiceTD V} {u : V}

/-- The surviving real names have precisely the old slots except
for the departing vertex. This works for an inactive departure too. -/
theorem forget_slots (hu : u ∈ td.bag) (fit : Program.InjectiveOnBag td.bag g)
    (stay : ∀ y ∈ td.bag.erase u, g y = f y)
    {x : Row (t+1) n m} (ready : Cut.Ready M td g x) :
    Program.InjectiveOnBag (td.bag.erase u) f ∧
    (∀ i, Forget.clear (g u) x.1 i = true ↔ ∃ y ∈ boundary M (.forgetV u td), f y = i) ∧
    ∀ i, (if i = g u then none else fromBag (boundary M td) g i) =
      fromBag (boundary M (.forgetV u td)) f i := by
  have nextFit : Program.InjectiveOnBag (td.bag.erase u) f := by
    intro a ha b hb e
    exact fit a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
      ((stay a ha).trans (e.trans (stay b hb).symm))
  have kept (i y) : y ∈ boundary M (.forgetV u td) ∧ f y = i ↔
      i ≠ g u ∧ y ∈ boundary M td ∧ g y = i := by
    constructor
    · rintro ⟨hy,rfl⟩
      obtain ⟨bag,sat⟩ := mem_inter.mp hy
      obtain ⟨ne,mem⟩ := mem_erase.mp bag
      exact ⟨fun eq => ne (fit y mem u hu ((stay y bag).trans eq)),
        mem_inter.mpr ⟨mem,sat⟩,stay y bag⟩
    · rintro ⟨ne,hy,rfl⟩
      obtain ⟨bag,sat⟩ := mem_inter.mp hy
      have mem : y ∈ td.bag.erase u := mem_erase.mpr ⟨fun e => ne (congrArg g e),bag⟩
      exact ⟨mem_inter.mpr ⟨mem,sat⟩,(stay y mem).symm⟩
  refine ⟨nextFit,?_,?_⟩
  · intro i
    constructor
    · intro hit
      have ne : i ≠ g u := by rintro rfl; simp [Forget.clear] at hit
      rw [Forget.clear,if_neg ne] at hit
      obtain ⟨y,hy,e⟩ := (ready_slots ready i).mp hit
      exact ⟨y,(kept i y).mpr ⟨ne,hy,e⟩⟩
    · rintro ⟨y,hy,e⟩
      obtain ⟨ne,mem,eq⟩ := (kept i y).mp ⟨hy,e⟩
      rw [Forget.clear,if_neg ne]
      exact (ready_slots ready i).mpr ⟨y,mem,eq⟩
  · intro i
    have before : Program.InjectiveOnBag (boundary M td) g :=
      fun a ha b hb => fit a (mem_inter.mp ha).1 b (mem_inter.mp hb).1
    have after : Program.InjectiveOnBag (boundary M (.forgetV u td)) f :=
      fun a ha b hb => nextFit a (mem_inter.mp ha).1 b (mem_inter.mp hb).1
    have test (y) : (if i = g u then none else fromBag (boundary M td) g i) = some y ↔
        fromBag (boundary M (.forgetV u td)) f i = some y := by
      rw [fromBag_iff after,kept]
      by_cases e : i = g u
      · simp [e]
      · rw [if_neg e,fromBag_iff before,and_iff_right e]
    cases h : fromBag (boundary M (.forgetV u td)) f i with
    | some y => exact (test y).mpr h
    | none =>
      cases e : (if i = g u then none else fromBag (boundary M td) g i) with
      | none => rfl
      | some y =>
        have bad := h.symm.trans ((test y).mp e)
        contradiction

end URMForestLift.Reduction.Graph
#print axioms URMForestLift.Reduction.Numbering.moved_read
#print axioms URMForestLift.Reduction.Numbering.moved_inj
#print axioms URMForestLift.Reduction.Numbering.moved_bag
#print axioms URMForestLift.Reduction.Graph.forget_slots
