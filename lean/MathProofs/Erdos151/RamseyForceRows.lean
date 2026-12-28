import MathProofs.Erdos151.RamseyBudgetRows

/-! Recover a lower bound on the original row lengths after enlargement.
If an independent set misses the full allowance of enlarged rows,
each remaining row must keep at least one point of its intersection.
A singleton intersection therefore forces that point. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch

def tightTests (g : List ℕ) (k : ℕ) (xs : List ℕ) :=
  (allRows g).filter fun z =>
    z.2 + (xs.filter fun a => z.1 &&& a == 0).length == k+1

def forcedBits (n : ℕ) (tests : List (ℕ × ℕ)) (a : ℕ) :=
  (List.range n).filter fun i =>
    a.testBit i && tests.any fun z => z.1 &&& a == 2^i

def costly (g : List ℕ) (k t : ℕ) (xs : List ℕ) : Bool :=
  let tests := tightTests g k xs
  decide (t < (xs.map fun a => (forcedBits g.length tests a).length).sum)

def Costly (g : List ℕ) (k d t : ℕ) : Prop :=
  ∀ xs ∈ survivors g k d t true, costly g k t xs = true

def Forced (gs : Family) (k d t : ℕ) : Prop :=
  ∀ g ∈ gs, Costly g k d t

variable {g : List ℕ} {gs hs : Family} {k d t lo hi : ℕ}

theorem Costly.of_all (ok : (survivors g k d t true).all (costly g k t) = true) :
    Costly g k d t := List.all_eq_true.mp ok

theorem costly_chunk
    (ok : (budgetChunk g k d t true lo hi).all (costly g k t) = true) :
    Between (survivors g k (d+1) t true) (fun ys => costly g k t ys = true) lo hi := by
  intro ys m left right
  apply List.all_eq_true.mp ok ys
  unfold survivors at m
  obtain ⟨mem,pass⟩ := List.mem_filter.mp m
  rw [within,List.mem_flatMap] at mem
  obtain ⟨a,i,tail⟩ := mem
  unfold budgetChunk
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a,?_,tail⟩,pass⟩
  split at tail
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp tail
    exact List.mem_filter.mpr ⟨i,decide_eq_true ⟨left,right⟩⟩
  exact (List.not_mem_nil tail).elim

theorem Costly.of_between
    (ok : Between (survivors g k d t true) (fun ys => costly g k t ys = true) 0 0) :
    Costly g k d t := fun xs i => ok xs i (Nat.zero_le _) (.inl rfl)

theorem Forced.cons (head : Costly g k d t) (tail : Forced gs k d t) :
    Forced (g :: gs) k d t := by
  intro a i
  rcases List.mem_cons.mp i with rfl|m
  · exact head
  exact tail a m

theorem Forced.nil : Forced [] k d t := fun _ i => (List.not_mem_nil i).elim

theorem Forced.append (a : Forced gs k d t) (b : Forced hs k d t) :
    Forced (gs ++ hs) k d t := by
  intro x i
  exact (List.mem_append.mp i).elim (a x) (b x)

end Erdos151.ActiveCuts.RowMasks.CutSearch
