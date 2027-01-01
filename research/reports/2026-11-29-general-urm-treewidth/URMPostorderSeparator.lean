import Init

/-!
Numerical core of the 3k+1-terminal separator argument. Root a bag
tree and duplicate a bag with zero new assignments to binarize it.
The label can store the bag itself. We count terminals assigned here,
not all terminals that occur in the bag.
-/
namespace URMSeparator

inductive Tree (α : Type) where
  | empty
  | bag (label : α) (own : Nat) (left right : Tree α)

namespace Tree
variable {α : Type}

def mass : Tree α → Nat
  | .empty => 0
  | .bag _ z l r => z + l.mass + r.mass

/-- The three sides are the two child subtrees and everything above.
Keeping the outside count is essential when the chosen bag is not
the original root. Each list entry refers to one occurrence of a bag. -/
def choices (total : Nat) : Tree α → List (α × Nat × Nat × Nat)
  | .empty => []
  | .bag s z l r => (s,l.mass,r.mass,total-(z+l.mass+r.mass)) ::
      (choices total l ++ choices total r)

theorem centroid (t : Tree α) (n : Nat) (large : n < 2*t.mass) :
    ∃ s i j u, (s,i,j,u) ∈ choices n t ∧ 2*i ≤ n ∧ 2*j ≤ n ∧ 2*u ≤ n := by
  induction t with
  | empty => simp [mass] at large
  | bag s z l r il ir =>
    rw [mass] at large
    rw [choices]
    by_cases a : n < 2*l.mass
    · obtain ⟨x,i,j,u,h,small⟩ := il a
      exact ⟨x,i,j,u,List.mem_cons_of_mem _ (List.mem_append_left _ h),small⟩
    by_cases b : n < 2*r.mass
    · obtain ⟨x,i,j,u,h,small⟩ := ir b
      exact ⟨x,i,j,u,List.mem_cons_of_mem _ (List.mem_append_right _ h),small⟩
    exact ⟨s,_,_,_,List.mem_cons_self,by omega,by omega,by omega⟩

theorem bag_sides (t : Tree α) (k : Nat) (eq : t.mass = 3*k+1) :
    ∃ s i j u, (s,i,j,u) ∈ choices t.mass t ∧ i ≤ 2*k ∧ j ≤ 2*k ∧ u ≤ 2*k := by
  obtain ⟨s,i,j,u,h,a,b,c⟩ := t.centroid t.mass (by omega)
  exact ⟨s,i,j,u,h,by omega,by omega,by omega⟩

end Tree

variable {α : Type} (weight : α → Nat)

def load (xs : List α) := (xs.map weight).sum

private theorem accumulate (k : Nat) (xs : List α) (u : Nat) (hu : u ≤ k)
    (enough : k < u + load weight xs) (small : ∀ x ∈ xs, weight x ≤ k) :
    ∃ left right, xs = left ++ right ∧
      k < u + load weight left ∧ u + load weight left ≤ 2*k := by
  induction xs generalizing u with
  | nil => simp [load] at enough; omega
  | cons x xs ih =>
    have a := small x List.mem_cons_self
    by_cases h : k < u + weight x
    · refine ⟨[x],xs,rfl,?_⟩
      simp [load]; omega
    simp only [load,List.map_cons,List.sum_cons] at enough
    obtain ⟨l,r,e,b,c⟩ := ih (u + weight x) (by omega) (by unfold load; omega)
      (fun y m => small y (List.mem_cons_of_mem _ m))
    refine ⟨x::l,r,by rw [e]; rfl,?_⟩
    simp only [load,List.map_cons,List.sum_cons] at b c ⊢
    omega

/-- Partition whole components, including any zero-weight ones. The
permutation prevents double use or loss of equal-sized components. -/
theorem split (k : Nat) (xs : List α) (total : 2*k < load weight xs)
    (upper : load weight xs ≤ 3*k+1) (small : ∀ x ∈ xs, weight x ≤ 2*k) :
    ∃ l r, xs.Perm (l ++ r) ∧ 0 < load weight l ∧ load weight l ≤ 2*k ∧
      0 < load weight r ∧ load weight r ≤ 2*k := by
  have select : ∃ l r, xs.Perm (l ++ r) ∧ k < load weight l ∧ load weight l ≤ 2*k := by
    by_cases h : ∃ x ∈ xs, k < weight x
    · obtain ⟨x,hx,hi⟩ := h
      letI := Classical.typeDecidableEq α
      exact ⟨[x],xs.erase x,List.perm_cons_erase hx,by simpa [load] using hi,
        by simpa [load] using small x hx⟩
    · have all : ∀ x ∈ xs, weight x ≤ k := by
        intro x hx
        exact Nat.le_of_not_gt (fun lt => h ⟨x,hx,lt⟩)
      obtain ⟨l,r,e,a,b⟩ := accumulate weight k xs 0 (Nat.zero_le _) (by omega) all
      exact ⟨l,r,e ▸ List.Perm.refl _,by omega,by omega⟩
  obtain ⟨l,r,e,a,b⟩ := select
  have balance : load weight xs = load weight l + load weight r := by
    unfold load
    rw [(e.map weight).sum_nat,List.map_append,List.sum_append]
  exact ⟨l,r,e,by omega,b,by omega,by omega⟩

/-- Each nonempty recursive problem consumes an interior vertex.
The pending weights are the sizes of the remaining interiors. -/
inductive Calls : List Nat → Nat → Prop where
  | stop (pending : List Nat) : Calls pending 0
  | visit {n count : Nat} {children pending : List Nat} : children.sum < n →
      Calls (children ++ pending) count → Calls (n::pending) (count+1)

theorem Calls.bound {pending : List Nat} {count : Nat} (run : Calls pending count) :
    count ≤ pending.sum := by
  induction run with
  | stop => exact Nat.zero_le _
  | visit less _ ih => rw [List.sum_append] at ih; rw [List.sum_cons]; omega

end URMSeparator

#print axioms URMSeparator.Tree.centroid
#print axioms URMSeparator.Tree.bag_sides
#print axioms URMSeparator.split
#print axioms URMSeparator.Calls.bound
