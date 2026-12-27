import URMAllocationLookup

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation
open KeyBits Routing Finset

variable {V : Type} [DecidableEq V] {b d t : ℕ} {e : BitField V d}
    {s : Finset V} {x : V}

/-- Descent through an introduction removes exactly its vertex. -/
theorem Tracks.clear {f : V → Fin b} {r : Bank b d}
    (h : Tracks e (insert x s) f r) (fresh : x ∉ s) :
    Tracks e s f (storeWord r (hot (f x)) (false,zero d)).value := by
  constructor
  · intro y hy
    have inside : y ∈ insert x s := mem_insert_of_mem hy
    have ne : f y ≠ f x := by
      intro eq
      have same := h.injective y inside x (mem_insert_self _ _) eq
      exact fresh (same ▸ hy)
    rw [store_at,if_neg ne,h.present y inside]
  · intro i hi
    rw [store_at] at hi
    by_cases eq : i = f x
    · rw [if_pos eq] at hi
      exact absurd hi Bool.false_ne_true
    · rw [if_neg eq] at hi
      obtain ⟨y,hy,fy⟩ := mem_image.mp (h.covered i hi)
      rcases mem_insert.mp hy with rfl|ys
      · exact (eq fy.symm).elim
      · exact mem_image.mpr ⟨y,ys,fy⟩

/-- Descent through a forget restores the forgotten vertex. No
previous association can be overwritten at the least free slot. -/
theorem Tracks.fill {f : V → Fin (t+1)} {r : Bank (t+1) d}
    (h : Tracks e (s.erase x) f r) (hx : x ∈ s) (small : (s.erase x).card < t+1) :
    Tracks e s (Program.restore (s.erase x) f x)
      (storeWord r (hot (vacant (s.erase x) f)) (true,e.bits x)).value := by
  have off := vacant_free (s.erase x) f small
  constructor
  · intro y hy
    by_cases eq : y = x
    · subst y
      simp only [Program.restore,if_true,store_at]
    · have mem := mem_erase.mpr ⟨eq,hy⟩
      have ne : f y ≠ vacant (s.erase x) f :=
        fun same => off (mem_image.mpr ⟨y,mem,same⟩)
      rw [Program.restore,if_neg eq,store_at,if_neg ne,h.present y mem]
  · intro i hi
    by_cases eq : i = vacant (s.erase x) f
    · exact mem_image.mpr ⟨x,hx,by simp [Program.restore,eq]⟩
    · rw [store_at,if_neg eq] at hi
      obtain ⟨y,hy,fy⟩ := mem_image.mp (h.covered i hi)
      obtain ⟨ne,ys⟩ := mem_erase.mp hy
      exact mem_image.mpr ⟨y,ys,by rw [Program.restore,if_neg ne,fy]⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Tracks.clear
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Tracks.fill
