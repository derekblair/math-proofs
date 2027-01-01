import URMStaticDAG

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static
variable {K V : Type} [DecidableEq K] {m n c : ℕ} {P : Set (Term V m)}

theorem make_place (n : ℕ) (k : K) {x : Term V m} (hx : x ∈ P)
    {xs : Blocks K V m} (sub : targets xs ⊆ P) :
    Make n P (priceA n m) (targets (place k x xs)) := by
  induction xs with
  | nil =>
    rw [place,targets_cons]
    exact reuse (Set.union_subset (Set.singleton_subset_iff.mpr hx) sub)
  | cons p ps ih =>
    obtain ⟨j,y⟩ := p
    rw [targets_cons] at sub
    have hy : y ∈ P := sub (Or.inl rfl)
    have tail : targets ps ⊆ P := fun _ h => sub (Or.inr h)
    rw [place]
    split
    · rw [targets_cons]
      refine (emit_block (n := n) (P := P) (c := priceA n m)
        (.alt x y) ⟨hx,hy⟩ le_rfl).weaken le_rfl ?_
      exact Set.union_subset Set.subset_union_right (tail.trans Set.subset_union_left)
    · rw [targets_cons]
      exact (ih tail).weaken le_rfl (Set.union_subset
        (Set.singleton_subset_iff.mpr (Or.inl hy)) Set.subset_union_right)

theorem make_group (n : ℕ) {xs : Blocks K V m} (sub : targets xs ⊆ P) :
    Make n P (xs.length * priceA n m) (targets (groupRows xs)) := by
  induction xs with
  | nil => exact reuse sub
  | cons p ps ih =>
    obtain ⟨k,x⟩ := p
    rw [targets_cons] at sub
    have hx : x ∈ P := sub (Or.inl rfl)
    have tail : targets ps ⊆ P := fun _ h => sub (Or.inr h)
    rw [groupRows,List.length_cons,Nat.succ_mul]
    exact (ih tail).thenDo (make_place n k (x := x) (Or.inl hx) Set.subset_union_right)

theorem make_fetch (n : ℕ) (k : K) {xs : Blocks K V m} (sub : targets xs ⊆ P) :
    Make n P 0 {fetch k xs} := by
  induction xs with
  | nil => exact emit_block .off trivial le_rfl
  | cons p ps ih =>
    obtain ⟨j,y⟩ := p
    rw [targets_cons] at sub
    rw [fetch]
    split
    · exact reuse (fun _ h => sub (Or.inl h))
    · exact ih (fun _ h => sub (Or.inr h))

/-- Each expansion shares the same preceding table. A right-side
expansion at a join is used once per left key. -/
theorem each_expand {xs : Blocks K V m} {g : K → Blocks K V m}
    (sub : targets xs ⊆ P) (step : ∀ k, Each n P c (g k)) :
    Each n P (c + priceP n m) (expand xs g) := by
  intro p hp
  obtain ⟨x,hx,y,hy,rfl⟩ := split_expand hp
  exact make_mul (sub (target_mem hx)) (step x.1 y hy)

theorem each_literals (n : ℕ) (P : Set (Term V m)) (xs : URMChoice.Rows K (Word m)) :
    Each n P 1 (literals xs) := by
  intro p hp
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  exact emit_block (.fixed q.2) trivial (Nat.zero_le _)

theorem each_edge {b : ℕ} (n : ℕ) (P : Set (Term V m))
    (e : Sym2 V) (x y : Fin b) (u : State b) : Each n P 1 (edgeRows m e x y u) := by
  intro p hp
  rcases List.mem_append.mp hp with l|r
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp l
    exact emit_block (.skip e _) trivial le_rfl
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp r
    exact emit_block (.take e _) trivial (Nat.zero_le _)

def perNode (b n m : ℕ) :=
  2^attemptBits b * (1 + priceP n m + priceP n m + priceA n m)

theorem make_node {b : ℕ} {xs : Blocks (State b) V m}
    (h : Each n P c xs) (len : xs.length ≤ attempts b)
    (price : c ≤ 1 + priceP n m + priceP n m) :
    Make n P (perNode b n m) (targets (groupRows xs)) := by
  have raw := (h.more price).all
  have allRows := raw.thenDo (make_group n (xs := xs) Set.subset_union_right)
  refine allRows.weaken ?_ Set.subset_union_right
  rw [← mul_add]
  exact Nat.mul_le_mul_right _ (len.trans (attempts_power b))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.make_place
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.make_group
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.make_fetch
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.each_expand
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.each_literals
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.each_edge
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.make_node
