import FiniteCountingProducts

namespace DisjointCountingBranches
open Matrix FiniteCountingProducts
open scoped BigOperators Matrix

variable {Q R A : Type*} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]

def branches (M : Counts Q) (N : Counts R) : Counts (Q ⊕ R) :=
  Matrix.fromBlocks M 0 0 N

theorem word_branches (M : A → Counts Q) (N : A → Counts R) (w : List A) :
    word (fun a => branches (M a) (N a)) w = branches (word M w) (word N w) := by
  induction w with
  | nil => simp [branches]
  | cons a w ih =>
    simp only [word_cons,ih]
    simp [branches,fromBlocks_multiply]

def sets (I : Finset Q) (J : Finset R) : Finset (Q ⊕ R) :=
  (I.map Function.Embedding.inl) ∪ (J.map Function.Embedding.inr)

omit [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] in
theorem sets_disjoint (I : Finset Q) (J : Finset R) :
    Disjoint (I.map (Function.Embedding.inl : Q ↪ Q ⊕ R))
      (J.map (Function.Embedding.inr : R ↪ Q ⊕ R)) := by
  simp [Finset.disjoint_left]

omit [Fintype Q] [Fintype R] in
theorem total_branches (M : Counts Q) (N : Counts R)
    (I F : Finset Q) (J G : Finset R) :
    total (branches M N) (sets I J) (sets F G) = total M I F + total N J G := by
  unfold total sets
  simp [branches,Finset.sum_union (sets_disjoint _ _),Finset.sum_map]

omit [Fintype Q] [Fintype R] [DecidableEq Q] [DecidableEq R] in
theorem ordinary_branches {M : Counts Q} {N : Counts R}
    (hM : ∀ s t, M s t≤1) (hN : ∀ s t, N s t≤1) :
    ∀ s t, branches M N s t≤1 := by
  intro s t
  cases s <;> cases t <;> simp [branches,hM,hN]

#print axioms word_branches
#print axioms total_branches
end DisjointCountingBranches
