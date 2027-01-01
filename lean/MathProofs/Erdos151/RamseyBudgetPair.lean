import MathProofs.Erdos151.RamseyBudgetRows

/-! Subdivide an expensive first-mask interval by the next mask.
Both rows use the full remaining pool for their compatibility filters.
The new bounds restrict only the two outer iterations. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch

def pairChunk (g : List ℕ) (k d t lo hi p q : ℕ) :=
  let pool := (choices g false).map (charged g k false)
  let first := pool.filter fun x => decide (lo ≤ x.bits ∧ (hi = 0 ∨ x.bits < hi))
  (first.flatMap fun x =>
    if (d+2)*x.size ≤ t then
      let nextPool := pool.filter (follows x)
      let second := nextPool.filter fun y => decide (p ≤ y.bits ∧ (q = 0 ∨ y.bits < q))
      second.flatMap fun y =>
        if (d+1)*y.size ≤ t-x.size then
          (within d (t-x.size-y.size) (nextPool.filter (follows y))).map
            (fun zs => x.bits :: y.bits :: zs)
        else []
    else []).filter (respects g k)

def SecondRange (ls : List (List ℕ)) (lo hi p q : ℕ) : Prop :=
  Between ls (fun ys => p ≤ ys.tail.headD 0 → (q = 0 ∨ ys.tail.headD 0 < q) → False) lo hi

variable {ls : List (List ℕ)} {lo hi p mid q : ℕ}

theorem SecondRange.join (a : SecondRange ls lo hi p mid) (b : SecondRange ls lo hi mid q) :
    SecondRange ls lo hi p q := by
  intro ys m l r u v
  rcases lt_or_ge (ys.tail.headD 0) mid with lt|ge
  · exact a ys m l r u (.inr lt)
  exact b ys m l r ge v

theorem SecondRange.finish (a : SecondRange ls lo hi 0 0) :
    Between ls (fun _ => False) lo hi :=
  fun ys m l r => a ys m l r (Nat.zero_le _) (.inl rfl)

theorem empty_pair_chunk {g : List ℕ} {k d t : ℕ}
    (ok : pairChunk g k d t lo hi p q = []) :
    SecondRange (survivors g k (d+2) t false) lo hi p q := by
  intro ys m l r u v
  unfold survivors at m
  obtain ⟨mem,pass⟩ := List.mem_filter.mp m
  rw [within,List.mem_flatMap] at mem
  obtain ⟨a,i,tail⟩ := mem
  split at tail
  next first =>
    obtain ⟨ws,j,rfl⟩ := List.mem_map.mp tail
    rw [within,List.mem_flatMap] at j
    obtain ⟨b,n,rest⟩ := j
    split at rest
    next second =>
      obtain ⟨zs,w,rfl⟩ := List.mem_map.mp rest
      suffices hit : a.bits :: b.bits :: zs ∈ pairChunk g k d t lo hi p q by
        rw [ok] at hit
        exact List.not_mem_nil hit
      unfold pairChunk
      refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a,?_,?_⟩,pass⟩
      · exact List.mem_filter.mpr ⟨i,decide_eq_true ⟨l,r⟩⟩
      rw [if_pos first]
      refine List.mem_flatMap.mpr ⟨b,?_,?_⟩
      · exact List.mem_filter.mpr ⟨n,decide_eq_true ⟨u,v⟩⟩
      rw [if_pos second]
      exact List.mem_map.mpr ⟨zs,w,rfl⟩
    exact (List.not_mem_nil rest).elim
  exact (List.not_mem_nil tail).elim

end Erdos151.ActiveCuts.RowMasks.CutSearch
