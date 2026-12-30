import URMPostorderBagBuild
import URMPostorderBagShape

/-!
Try successive bag sizes with no supplied parameter. Return the total
number of terminal assignments tested, the successful guess and the tree.
The final fallback is reached only at a guess larger than the graph.
-/
namespace URMSeparator.Build

def scan (adj : Adj) (U : List Nat) : Nat → Nat → Nat × Nat × Bags
  | 0, k => (0,k,.bag U 0 .empty .empty)
  | n+1, k =>
    let a := grow adj k U.length [] U
    match a.2 with
    | some d => (a.1,k,d)
    | none =>
      let b := scan adj U n (k+1)
      (a.1+b.1,b.2)

variable {adj : Adj} {U : List Nat} {k n m : Nat} {d : Bags}

private theorem scan_spec (hu : U.Nodup) (w : Tree.Witness adj U m d)
    (le : k ≤ m) (last : U.length < k+n) :
    let a := scan adj U n k
    a.1 ≤ (m+1-k)*(U.length * 3^(3*m+1)) ∧ k ≤ a.2.1 ∧ a.2.1 ≤ m ∧
      Result adj U [] a.2.1 a.2.2 := by
  induction n generalizing k with
  | zero =>
    exact ⟨Nat.zero_le _,Nat.le_refl _,le,single (k := k) _ (by simp) (by omega)⟩
  | succ n ih =>
    obtain ⟨count,out⟩ := grow_spec (X := []) (I := U) (adj := adj) (k := k)
      hu (Nat.zero_le _) (Nat.le_refl _)
    have cost := Nat.le_trans count
      (Nat.mul_le_mul_left U.length (Nat.pow_le_pow_right (by decide : 0 < 3)
        (show 3*k+1 ≤ 3*m+1 by omega)))
    rw [scan]
    dsimp only
    split
    · rename_i t e
      rw [e] at out
      exact ⟨Nat.le_trans cost (Nat.le_mul_of_pos_left _ (by omega)),Nat.le_refl _,le,out⟩
    · rename_i e
      rw [e] at out
      have lt : k < m := by
        by_cases eq : k = m
        · subst k; exact False.elim (out d w)
        omega
      obtain ⟨c,a,b,h⟩ := ih (k := k+1) lt (by omega)
      refine ⟨?_,Nat.le_trans (Nat.le_succ k) a,b,h⟩
      have eq : m+1-k = m+1-(k+1)+1 := by omega
      rw [eq,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add c cost

/-- No width or witness is an input. -/
def search (adj : Adj) (U : List Nat) := scan adj U U.length 1

theorem bound (hu : U.Nodup) (w : Tree.Witness adj U (k+1) d) :
    let a := search adj U
    a.1 ≤ (k+1)*(U.length * 3^(3*(k+1)+1)) ∧ 1 ≤ a.2.1 ∧ a.2.1 ≤ k+1 ∧
      Result adj U [] a.2.1 a.2.2 :=
  scan_spec hu w (Nat.succ_pos _) (by omega)

variable {E : Type}

/-- Only labels occurring in records are enumerated. -/
def labels (f : E → Nat × Nat) (es : List E) :=
  Shape.distinct (es.flatMap fun e => [(f e).1,(f e).2])

def graph (f : E → Nat × Nat) (es : List E) : Adj :=
  fun x y => es.any (fun e => decide (f e = (x,y)))

theorem labels_bound (f : E → Nat × Nat) (es : List E) :
    (labels f es).length ≤ 2*es.length := by
  have size : (es.flatMap fun e => [(f e).1,(f e).2]).length = 2*es.length := by
    induction es with
    | nil => rfl
    | cons e es ih => simp [ih,Nat.mul_add]
  rw [← size]
  exact (Shape.distinct_nodup _).length_le_of_subset (fun _ m => Shape.distinct_mem.mp m)

def group (f : E → Nat × Nat) (es : List E) : Nat × Nat × Shape E :=
  let a := search (graph f es) (labels f es)
  (a.1,a.2.1,Shape.assign f a.2.2 es)

/-- For any binary bag witness of width t on the incident vertices.
The input list may include payloads and arbitrary endpoint orientations. -/
theorem group_bound (f : E → Nat × Nat) (es : List E) {t : Nat}
    (w : Tree.Witness (graph f es) (labels f es) (t+1) d) :
    let a := group f es
    a.1 ≤ (t+1)*(2*es.length * 3^(3*(t+1)+1)) ∧ 1 ≤ a.2.1 ∧ a.2.1 ≤ t+1 ∧
      a.2.2.Trim ∧ a.2.2.rows.Perm es ∧ a.2.2.width f ≤ 4*(t+1) := by
  obtain ⟨count,lo,hi,h⟩ := bound (Shape.distinct_nodup _) w
  have edges : ∀ e ∈ es, (f e).1 ∈ labels f es ∧ (f e).2 ∈ labels f es ∧
      graph f es (f e).1 (f e).2 = true := by
    intro e m
    exact ⟨Shape.distinct_mem.mpr (List.mem_flatMap.mpr ⟨e,m,by simp⟩),
      Shape.distinct_mem.mpr (List.mem_flatMap.mpr ⟨e,m,by simp⟩),
      List.any_eq_true.mpr ⟨e,m,by simp⟩⟩
  obtain ⟨trim,perm,size⟩ := Shape.of_witness h.tree f es edges
  refine ⟨Nat.le_trans count (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (labels_bound f es))),
    lo,hi,trim,perm,Nat.le_trans size ?_⟩
  omega

end URMSeparator.Build

#print axioms URMSeparator.Build.search
#print axioms URMSeparator.Build.bound
#print axioms URMSeparator.Build.labels_bound
#print axioms URMSeparator.Build.group
#print axioms URMSeparator.Build.group_bound
