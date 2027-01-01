import URMStaticRange

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static
variable {K V : Type} {m n c d : ℕ}

/-- Names can be re-used at no charge. To emit a new block the
arguments must have been emitted earlier. Constants and input
projections are free, and each skip may need one XOR with true. -/
def ready (S : Set (Term V m)) : Term V m → Prop
  | .mul x y => x ∈ S ∧ y ∈ S
  | .alt x y => x ∈ S ∧ y ∈ S
  | _ => True

def fee (n : ℕ) : Term V m → ℕ
  | .skip _ _ => 1
  | .mul _ _ => priceP n m
  | .alt _ _ => priceA n m
  | _ => 0

/-- A finite straight-line construction. The index counts all gates
paid so far. The set records available results, with unrestricted fan-out. -/
inductive Built (n : ℕ) : ℕ → Set (Term V m) → Prop where
  | start : Built n 0 ∅
  | step {i S} (h : Built n i S) (z : Term V m) (ok : ready S z) :
      Built n (i + fee n z) (insert z S)

/-- Extend any construction that supplies P. No charge for the
construction of P is included in the additional budget c. -/
def Make (n : ℕ) (P : Set (Term V m)) (c : ℕ) (Q : Set (Term V m)) : Prop :=
  ∀ i S, Built n i S → P ⊆ S →
    ∃ j T, Built n j T ∧ j ≤ i + c ∧ S ⊆ T ∧ Q ⊆ T

variable {P Q R : Set (Term V m)}

theorem reuse (h : Q ⊆ P) : Make n P c Q := by
  intro i S old sub
  exact ⟨i,S,old,Nat.le_add_right _ _,Set.Subset.rfl,h.trans sub⟩

theorem emit_block (z : Term V m) (h : ready P z) (le : fee n z ≤ c) :
    Make n P c {z} := by
  intro i S old sub
  have ok : ready S z := by
    cases z with
    | mul x y => exact ⟨sub h.1,sub h.2⟩
    | alt x y => exact ⟨sub h.1,sub h.2⟩
    | _ => trivial
  exact ⟨_,_,old.step z ok,Nat.add_le_add_left le i,Set.subset_insert _ _,
    Set.singleton_subset_iff.mpr (Set.mem_insert _ _)⟩

theorem Make.weaken (h : Make n P c Q) (le : c ≤ d) (sub : R ⊆ P ∪ Q) :
    Make n P d R := by
  intro i S old inc
  obtain ⟨j,T,hj,b,l,r⟩ := h i S old inc
  exact ⟨j,T,hj,b.trans (Nat.add_le_add_left le i),l,
    sub.trans (Set.union_subset (inc.trans l) r)⟩

theorem Make.thenDo (h : Make n P c Q) (g : Make n (P ∪ Q) d R) :
    Make n P (c+d) R := by
  intro i S old inc
  obtain ⟨j,T,hj,b,l,r⟩ := h i S old inc
  obtain ⟨k,U,hk,e,v,w⟩ := g j T hj (Set.union_subset (inc.trans l) r)
  exact ⟨k,U,hk,by omega,l.trans v,w⟩

theorem Make.both (h : Make n P c Q) (g : Make n P d R) :
    Make n P (c+d) (Q ∪ R) := by
  intro i S old inc
  obtain ⟨j,T,hj,b,l,r⟩ := h i S old inc
  obtain ⟨k,U,hk,e,v,w⟩ := g j T hj (inc.trans l)
  exact ⟨k,U,hk,by omega,l.trans v,Set.union_subset (r.trans v) w⟩

def targets (xs : Blocks K V m) : Set (Term V m) := {z | ∃ k, (k,z) ∈ xs}

theorem target_mem {xs : Blocks K V m} {p : K × Term V m} (h : p ∈ xs) :
    p.2 ∈ targets xs := ⟨p.1,h⟩

theorem targets_cons (k : K) (z : Term V m) (xs : Blocks K V m) :
    targets ((k,z)::xs) = {z} ∪ targets xs := by
  ext y
  constructor
  · rintro ⟨j,h⟩
    rcases List.mem_cons.mp h with eq|tail
    · exact Or.inl (congrArg Prod.snd eq)
    · exact Or.inr ⟨j,tail⟩
  · rintro (h|⟨j,h⟩)
    · change y = z at h
      subst y
      exact ⟨k,by simp⟩
    · exact ⟨j,List.mem_cons_of_mem _ h⟩

def Each (n : ℕ) (P : Set (Term V m)) (c : ℕ) (xs : Blocks K V m) :=
  ∀ p ∈ xs, Make n P c {p.2}

theorem Each.all {xs : Blocks K V m} (h : Each n P c xs) :
    Make n P (xs.length*c) (targets xs) := by
  induction xs with
  | nil => exact reuse (by simp [targets])
  | cons p ps ih =>
    obtain ⟨k,z⟩ := p
    rw [targets_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact (h (k,z) (by simp)).both (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem Each.more {xs : Blocks K V m} (h : Each n P c xs) (le : c ≤ d) :
    Each n P d xs := by
  intro p hp
  exact (h p hp).weaken le Set.subset_union_right

theorem make_mul {x y : Term V m} (hx : x ∈ P) (hy : Make n P c {y}) :
    Make n P (c + priceP n m) {Term.mul x y} :=
  hy.thenDo (emit_block (.mul x y) ⟨Or.inl hx,Or.inr rfl⟩ le_rfl)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.reuse
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.emit_block
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Make.weaken
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Make.thenDo
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Make.both
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.target_mem
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.targets_cons
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Each.all
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Each.more
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.make_mul
