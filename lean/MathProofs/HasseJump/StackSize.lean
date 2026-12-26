import MathProofs.HasseJump.StackInvariant

/-! # Coded sizes of both stacks at every prefix of the traversal -/
namespace HasseJump.Frontier.Transfer.Traversal
open Binary HasseTreedepth Param Transport

def recordBudget (n : ℕ) :=
  n + 2 * listBudget n n + listBudget n (3*n+1) + 7

def storeBudget (n b u d : ℕ) :=
  let m := d + 2 + b*b + 2*n
  let result := listBudget n n + listBudget u (u+3*m+2) + 1
  listBudget (2*n+1) (recordBudget n) + listBudget (n+1) result + 1

theorem Shape.size {n : ℕ} {g : Graph} (h : Shape n g) :
    csize g ≤ listBudget n (3*n+1) := by
  apply listBudget_bound h.1
  intro row hr
  exact (csize_bools row).trans (Nat.succ_le_succ (Nat.mul_le_mul_left 3 (h.2 row hr)))

theorem Named.size {n : ℕ} {b : List ℕ} (h : Named (List.range n) b) :
    csize b ≤ listBudget n n := by
  obtain ⟨D,rfl⟩ := h
  apply listBudget_bound
  · exact (List.length_filter_le _ _).trans (by simp)
  · intro x hx
    rw [csize_nat]
    exact List.mem_range.mp (List.mem_filter.mp hx).1

theorem ReadyJob.size {n k : ℕ} {g : Graph} {j : Job}
    (h : ReadyJob (List.range n) g k j) :
    csize (encodeJob (List.range n) j) ≤ recordBudget n := by
  cases j with
  | join b =>
    have bag := h.1.size
    have tag := csize_bool_le false
    simp only [encodeJob,joinCode,csize_prod,csize_nat,csize_nil,recordBudget]
    unfold listBudget at bag ⊢
    omega
  | visit t D B H =>
    obtain ⟨fuel,_,_,shape,_⟩ := h
    rw [List.length_range] at fuel shape
    have d := Named.size (b := listing (List.range n) D) (n := n) ⟨D,rfl⟩
    have a := Named.size (b := listing (List.range n) B) (n := n) ⟨B,rfl⟩
    have mask := shape.size
    have tag := csize_bool_le true
    simp only [encodeJob,visitCode,csize_prod,csize_nat,recordBudget]
    omega

theorem stacks_size {n k : ℕ} {g : Graph} {w : Matrix} {s : Stacks}
    (ready : Ready (List.range n) g k s) (safe : Safe w (5*k+1) n s) :
    csize (encodeStacks (List.range n) s) ≤
      storeBudget n (5*k+1) (Q (5*k+1+1)) (csize w) := by
  unfold encodeStacks storeBudget
  rw [csize_prod]
  refine Nat.succ_le_succ (Nat.add_le_add ?_ ?_)
  · apply listBudget_bound (by simpa only [List.length_map] using safe.1)
    intro a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    exact (ready.1 j hj).size
  · apply listBudget_bound safe.2.1
    intro r hr
    change csize r.1 + csize r.2 + 1 ≤ _
    exact Nat.succ_le_succ (Nat.add_le_add (ready.2 r hr).size (safe.2.2 r hr).2.size)

def beginStore (n : ℕ) (g : Graph) : Store :=
  ([visitCode n (List.range n) [] g],[])

theorem encode_initial (n : ℕ) (g : Graph) :
    encodeStacks (List.range n) (initial (List.range n) g) = beginStore n g := by
  have full : listing (List.range n) (List.range n).toFinset = List.range n := by
    apply List.filter_eq_self.mpr
    exact fun _ h => decide_eq_true (List.mem_toFinset.mpr h)
  have empty : listing (List.range n) ∅ = [] := by simp [listing]
  simp only [encodeStacks,initial,List.map_cons,List.map_nil,encodeJob,List.length_range,
    full,empty,beginStore]

theorem ready_initial {n t f : ℕ} {g : Graph} (shape : Shape n g)
    (fit : (plan (List.range n) g t).Fits (5*(t+1)+1) f) :
    Ready (List.range n) g (t+1) (initial (List.range n) g) := by
  refine ⟨List.forall_mem_cons.mpr ⟨?_,by simp⟩,by simp [initial]⟩
  exact ⟨le_rfl,Finset.Subset.refl _,Finset.empty_subset _,by simpa using shape,f,fit⟩

theorem prefix_size {n t f : ℕ} {g : Graph} (w : Matrix) (shape : Shape n g)
    (fit : (plan (List.range n) g t).Fits (5*(t+1)+1) f) (hf : f ≤ n)
    {i : ℕ} (hi : i ≤ 3*n+1) :
    csize ((tick (List.range n) g (t+1) w)^[i] (beginStore n g)) ≤
      storeBudget n (5*(t+1)+1) (Q (5*(t+1)+1+1)) (csize w) := by
  have sim := simulate (List.range n) g (t+1) w List.nodup_range _
    (ready_initial shape fit) i
  have run := execute (List.range n) g t w fit (by simpa using hf)
  rw [← encode_initial,sim.1]
  have safe := run.2 i (by simpa only [List.length_range] using hi)
  rw [List.length_range] at safe
  exact stacks_size sim.2 safe

section Polynomial
variable {α : Type} {s a b u d : α → ℕ}

private theorem poly_list (ha : PolyIn a s) (hb : PolyIn b s) :
    PolyIn (fun i => listBudget (a i) (b i)) s :=
  ((ha.mul hb).add ha).add (PolyIn.const 1)

theorem poly_store (ha : PolyIn a s) (hb : PolyIn b s) (hu : PolyIn u s) (hd : PolyIn d s) :
    PolyIn (fun i => storeBudget (a i) (b i) (u i) (d i)) s := by
  have twice := (PolyIn.const 2).mul ha
  have v := poly_list ha ha
  have mask := poly_list ha (((PolyIn.const 3).mul ha).add (PolyIn.const 1))
  have recSize := ((ha.add ((PolyIn.const 2).mul v)).add mask).add (PolyIn.const 7)
  have m := ((hd.add (PolyIn.const 2)).add (hb.mul hb)).add twice
  have tab := poly_list hu ((hu.add ((PolyIn.const 3).mul m)).add (PolyIn.const 2))
  have result := (v.add tab).add (PolyIn.const 1)
  exact ((poly_list (twice.add (PolyIn.const 1)) recSize).add
    (poly_list (ha.add (PolyIn.const 1)) result)).add (PolyIn.const 1)

end Polynomial
end HasseJump.Frontier.Transfer.Traversal
