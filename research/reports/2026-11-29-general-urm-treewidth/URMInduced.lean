import URMPieceWitness

namespace URMForestLift.Reduction.Piece

variable {I V R : Type} [LinearOrder R]
variable (p : I → V × V) (A : Set V) (m : I → Bool) (r : V → R)

def induced (a : Set I) : Set I := {i | i ∈ a ∧ (p i).1 ∈ A ∧ (p i).2 ∈ A}

def scored : Data I V (R ×ₗ Bool) R :=
  ⟨p, fun i => toLex (min (r (p i).1) (r (p i).2), !m i),
    fun w => (ofLex w).2 = false, r⟩

@[simp] theorem selected_iff (i : I) :
    (scored p m r).selected ((scored p m r).weight i) ↔ m i = true := by
  simp [scored]

variable (a c : Set I) (X B : Set V) (s : I → Prop)

/-- Reject selected inactive edges even if the forest never sees them. -/
def Valid :=
  (∀ i ∈ a, m i = true → i ∈ induced p A a) ∧
  Witness (scored p m r) (induced p A a) (X ∩ A) (B ∩ A) s

theorem inactiveVertex (x : V) (h : x ∉ A) :
    Valid p A m r a (insert x X) (insert x B) s ↔ Valid p A m r a X B s := by
  have eq (Y : Set V) : insert x Y ∩ A = Y ∩ A := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_insert_iff]
    grind
  simp only [Valid, eq]

theorem inactiveForget (x : V) (h : x ∉ A) :
    Valid p A m r a X (B \ {x}) s ↔ Valid p A m r a X B s := by
  have eq : (B \ {x}) ∩ A = B ∩ A := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_diff, Set.mem_singleton_iff]
    grind
  simp only [Valid, eq]

theorem inactiveEdge (i : I) (h : ¬ ((p i).1 ∈ A ∧ (p i).2 ∈ A)) :
    Valid p A m r (insert i a) X B s ↔ m i = false ∧ Valid p A m r a X B s := by
  have eq : induced p A (insert i a) = induced p A a := by
    ext j
    simp only [induced, Set.mem_setOf_eq, Set.mem_insert_iff]
    grind
  unfold Valid
  rw [eq]
  have hi : i ∉ induced p A a := fun z => h z.2
  rw [Set.forall_mem_insert]
  grind

theorem activeEdge (i : I) (h : (p i).1 ∈ A ∧ (p i).2 ∈ A) :
    induced p A (insert i a) = insert i (induced p A a) := by
  ext j
  simp only [induced, Set.mem_setOf_eq, Set.mem_insert_iff]
  grind

theorem inducedUnion : induced p A (a ∪ c) = induced p A a ∪ induced p A c := by
  ext i
  simp only [induced, Set.mem_setOf_eq, Set.mem_union]
  tauto

theorem inducedInside (h : ∀ i ∈ a, (p i).1 ∈ X ∧ (p i).2 ∈ X) :
    Inside (scored p m r) (induced p A a) (X ∩ A) := by
  rintro i ⟨hi,l,k⟩ x (e|e)
  · subst x; exact (show (p i).1 ∈ X ∩ A from ⟨(h i hi).1,l⟩)
  · subst x; exact (show (p i).2 ∈ X ∩ A from ⟨(h i hi).2,k⟩)

end URMForestLift.Reduction.Piece
#print axioms URMForestLift.Reduction.Piece.selected_iff
#print axioms URMForestLift.Reduction.Piece.inactiveVertex
#print axioms URMForestLift.Reduction.Piece.inactiveForget
#print axioms URMForestLift.Reduction.Piece.inactiveEdge
#print axioms URMForestLift.Reduction.Piece.activeEdge
#print axioms URMForestLift.Reduction.Piece.inducedUnion
#print axioms URMForestLift.Reduction.Piece.inducedInside
