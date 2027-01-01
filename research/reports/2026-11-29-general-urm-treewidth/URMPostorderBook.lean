import URMPostorderRadix

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
variable {b n m : ℕ}

/-- A loop or a pair of parallel edges also fails this test. For
each occurrence try to link its ends without that occurrence. -/
def passes (s : Row b n m) : Bool :=
  let p := s.2.2.1
  decide ((∀ i, ¬ linked p (fun e => decide (e ≠ i)) (p i).1 (p i).2 = true) ∧
    ∀ i, s.1 i = false → s.2.1 i = false ∧ ∀ e,
      (p e).1 ≠ .inl i ∧ (p e).2 ≠ .inl i)

theorem passes_iff (s : Row b n m) : passes s = true ↔ Clean s := by
  simp only [passes,decide_eq_true_eq,linked_iff]
  constructor
  · rintro ⟨h,r⟩
    exact ⟨by simpa only [Acyclic,true_implies,true_and] using h,r⟩
  · intro h
    exact ⟨by simpa only [Acyclic,true_implies,true_and] using h.forest,h.unused⟩

/-- A clean presentation can be canonicalized whether or not it was
the first in its orbit. Holes and rejected rows use a fixed default. -/
def sanitize (b : ℕ) : Option (Candidates b) → State b
  | none => key (initial b)
  | some c => if passes c.2.2 then key c.2.2 else key (initial b)

theorem sanitize_good (c : Option (Candidates b)) : Good (sanitize b c) := by
  cases c with
  | none => exact initial_good b
  | some c =>
    rw [sanitize]
    split
    next h =>
      exact ⟨clean_canonical _ ((passes_iff _).mp h),Nat.le_of_lt_succ c.1.isLt,
        Nat.le_of_lt_succ c.2.1.isLt,canonical_idem _⟩
    next => exact initial_good b

def locate (u : State b) : Address b :=
  if h : u.1 ≤ 3*b ∧ u.2.1 ≤ 3*b then
    packCandidate ⟨⟨u.1,Nat.lt_succ_of_le h.1⟩,⟨u.2.1,Nat.lt_succ_of_le h.2⟩,u.2.2⟩
  else 0

def resolve (a : Address b) := sanitize b (readCandidate a)

theorem resolve_locate (u : State b) (h : Good u) : resolve (locate u) = u := by
  rcases u with ⟨n,m,s⟩
  have test : passes s = true := (passes_iff s).mpr h.1
  have eq : canonical s = s := h.2.2.2
  rw [resolve,locate,dite_eq_left ⟨h.2.1,h.2.2.1⟩,read_pack,sanitize]
  simp only [test,ite_true,key,eq]

def directory (b : ℕ) : Book b :=
  ⟨locate,resolve,fun _ => sanitize_good _,resolve_locate⟩

/-- Only a canonical address can be queried by the evaluator.
The test is independent of how many addresses alias the default. -/
theorem canonical_address (a : Address b) :
    locate (resolve a) = a ↔ ∃ u : State b, Good u ∧ locate u = a := by
  refine ⟨fun e => ⟨_,(directory b).good a,e⟩,?_⟩
  rintro ⟨u,hu,rfl⟩
  rw [resolve_locate u hu]

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.passes_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.sanitize_good
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.resolve_locate
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.directory
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.canonical_address
