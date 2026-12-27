import URMAllocationBank

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation
open KeyBits Finset
open Routing (hot)

variable {V : Type} [DecidableEq V] {b d t : ℕ}

/-- Every bag vertex has its prescribed word. There are no live
slots outside the image of the bag. -/
structure Tracks (e : BitField V d) (s : Finset V) (f : V → Fin b)
    (r : Bank b d) : Prop where
  present : ∀ x ∈ s, r (f x) = (true,e.bits x)
  covered : ∀ i, (r i).1 = true → i ∈ s.image f

theorem blank_tracks (e : BitField V d) (f : V → Fin b) :
    Tracks e ∅ f (blank b d) := by
  constructor <;> simp [blank]

variable {e : BitField V d} {s : Finset V} {f : V → Fin b} {r : Bank b d}

theorem Tracks.injective (h : Tracks e s f r) :
    ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y := by
  intro x hx y hy eq
  have same := (h.present x hx).symm.trans ((congrArg r eq).trans (h.present y hy))
  exact e.inj (congrArg Prod.snd same)

theorem Tracks.locate (h : Tracks e s f r) {x : V} (hx : x ∈ s) :
    (seek (matchesWord r (e.bits x))).value = hot (f x) := by
  apply seek_first
  · rw [matches_iff,h.present x hx]
    exact ⟨rfl,rfl⟩
  · intro i hi
    obtain ⟨live,word⟩ := (matches_iff _ _ _).mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (h.covered i live)
    rw [h.present y hy] at word
    have eq : y = x := e.inj word
    exact le_of_eq (congrArg f eq.symm)

theorem Tracks.open_iff (h : Tracks e s f r) (i : Fin b) :
    (unused r i).value = true ↔ i ∈ univ \ s.image f := by
  rw [unused_iff,mem_sdiff]
  constructor
  · intro off
    refine ⟨mem_univ _,?_⟩
    intro mem
    obtain ⟨x,hx,rfl⟩ := mem_image.mp mem
    exact off (by rw [h.present x hx])
  · exact fun hfree live => hfree.2 (h.covered i live)

/-- Find the schedule's least vacancy even when the occupied slots
do not form an initial segment. -/
theorem Tracks.vacancy {g : V → Fin (t+1)} {a : Bank (t+1) d}
    (h : Tracks e s g a) (small : s.card < t+1) :
    (seek (unused a)).value = hot (vacant s g) := by
  have yes : vacant s g ∈ univ \ s.image g :=
    mem_sdiff.mpr ⟨mem_univ _,vacant_free s g small⟩
  have ne : (univ \ s.image g).Nonempty := ⟨_,yes⟩
  refine seek_first _ _ ((h.open_iff _).mpr yes) ?_
  intro i hi
  simp only [vacant,dif_pos ne]
  exact min'_le _ _ ((h.open_iff i).mp hi)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.blank_tracks
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Tracks.injective
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Tracks.locate
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Tracks.open_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Tracks.vacancy
