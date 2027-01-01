import URMPostorderPacket

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins

open URMTreewidth Finset

abbrev Slots (p t : ℕ) := Fin (t+1) → Bool × BitVec p
variable {p t : ℕ}

def Holds (r : Slots p t) (s : Finset (BitVec p)) (f : BitVec p → Fin (t+1)) : Prop :=
  ∀ i x, r i = (true,x) ↔ x ∈ s ∧ f x = i

def codec (p t : ℕ) : Codec (Slots p t) ((t+1)*(1+p)) :=
  Codec.vector (t+1) (Codec.flag.both (Codec.word p))

def blank (p t : ℕ) : Slots p t := fun _ => (false,0)

def test (r : Slots p t) (x : BitVec p) (i : Fin (t+1)) :=
  (r i).1 && (same (r i).2 x).bits

theorem test_eq (r : Slots p t) (x : BitVec p) (i : Fin (t+1)) :
    test r x i = true ↔ r i = (true,x) := by
  simp only [test,Bool.and_eq_true,same_bits,Prod.mk.injEq,Prod.ext_iff]

def first (s : Finset (Fin (t+1))) : Fin (t+1) :=
  if h : s.Nonempty then s.min' h else 0

def index (r : Slots p t) (x : BitVec p) :=
  first (univ.filter fun i => test r x i = true)

def gap (r : Slots p t) := first (univ.filter fun i => (r i).1 = false)

/-- The predicate for the least vacancy uses only the occupancy
bits at earlier indices. It is also valid for the first slot. -/
theorem gap_pin (r : Slots p t) (i : Fin (t+1)) (free : ∃ j, (r j).1 = false) :
    gap r = i ↔ (r i).1 = false ∧ ∀ j, j < i → (r j).1 = true := by
  let a := univ.filter fun j => (r j).1 = false
  obtain ⟨k,hk⟩ := free
  have ne : a.Nonempty := ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  have mem : (r (a.min' ne)).1 = false := (mem_filter.mp (min'_mem a ne)).2
  change first a = i ↔ _
  rw [first,dite_eq_left ne]
  constructor
  · rintro rfl
    refine ⟨mem,fun j hj => ?_⟩
    cases h : (r j).1 with
    | true => rfl
    | false => exact (not_le.mpr hj (min'_le a j (mem_filter.mpr ⟨mem_univ _,h⟩))).elim
  · rintro ⟨vac,earlier⟩
    refine le_antisymm (min'_le a i (mem_filter.mpr ⟨mem_univ _,vac⟩)) (le_of_not_gt ?_)
    exact fun lt => Bool.false_ne_true (mem.symm.trans (earlier _ lt))

def clear (r : Slots p t) (x : BitVec p) : Slots p t :=
  fun i => if test r x i then (false,0) else r i

def place (r : Slots p t) (x : BitVec p) : Slots p t :=
  fun i => if gap r = i then (true,x) else r i

variable {r : Slots p t} {s : Finset (BitVec p)} {f : BitVec p → Fin (t+1)}
  {x : BitVec p}

theorem Holds.index_eq (h : Holds r s f) (hx : x ∈ s) : index r x = f x := by
  have eq : (univ.filter fun i => test r x i = true) = {f x} := by
    ext i
    rw [mem_filter,test_eq,h,mem_singleton]
    simp [hx]; exact eq_comm
  rw [index,eq,first,dite_eq_left (singleton_nonempty _)]
  exact mem_singleton.mp (min'_mem _ _)

theorem Holds.clear (h : Holds r (insert x s) f) (fresh : x ∉ s) :
    Holds (clear r x) s f := by
  intro i y
  by_cases e : y = x
  · subst y
    simp only [Pins.clear,test_eq]
    split <;> simp_all
  · have keep : (Pins.clear r x) i = (true,y) ↔ r i = (true,y) := by
      simp only [Pins.clear,test_eq]
      split
      next eq => simp [eq,Ne.symm e]
      next => exact Iff.rfl
    rw [keep,h,mem_insert]
    simp [e]

theorem Holds.gap_eq (h : Holds r s f) : gap r = vacant s f := by
  have eq : (univ.filter fun i => (r i).1 = false) = univ \ s.image f := by
    ext i
    have used : (r i).1 = true ↔ i ∈ s.image f := by
      constructor
      · intro hi
        exact mem_image.mpr ⟨(r i).2,(h i _).mp (Prod.ext hi rfl)⟩
      · intro hi
        obtain ⟨y,hy,he⟩ := mem_image.mp hi
        rw [(h i y).mpr ⟨hy,he⟩]
    simp [← used]
  rw [gap,eq]
  rfl

theorem Holds.place (h : Holds r (s.erase x) f) (hx : x ∈ s) (size : s.card ≤ t+1) :
    Holds (place r x) s (restore (s.erase x) f x) := by
  have free := vacant_free (s.erase x) f (by rw [card_erase_of_mem hx]; omega)
  intro i y
  rw [Pins.place,h.gap_eq,restore]
  by_cases eq : y = x
  · subst y
    split
    next e => simp [hx,e]
    next e => rw [h]; simp [e]
  · rw [ite_eq_right eq]
    split
    next e =>
      have no : ¬(y ∈ s ∧ f y = i) :=
        fun ⟨m,u⟩ => free (mem_image.mpr ⟨y,mem_erase.mpr ⟨eq,m⟩,u.trans e.symm⟩)
      simp [Ne.symm eq,no]
    next => rw [h]; simp [eq]

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.codec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.test_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.gap_pin
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Holds.index_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Holds.clear
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Holds.gap_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Holds.place
