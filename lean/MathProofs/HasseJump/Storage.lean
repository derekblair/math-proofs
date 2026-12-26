import MathProofs.HasseJump.Routing

/-! # Storage of retained binary tables on branching schedules -/
namespace HasseJump.Frontier.Transfer
open Binary HasseTreedepth Param Certificate Transport

theorem fits_transfer {n m : ℕ} {u : List State} {p t : Rows}
    (hu : csize u ≤ n) (hp : Binary.Fits n m p) (ht : Binary.Fits n m t)
    (b c : List ℕ) (codes : List (List ℕ)) :
    Binary.Fits n (m+1) (transfer b c codes u p t) := by
  unfold transfer
  apply fits_combine_words hu hp
  intro e he
  obtain ⟨r,hr,he⟩ := List.mem_flatMap.mp he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  obtain ⟨g,_,he⟩ := List.mem_flatMap.mp he
  dsimp only at he
  split at he
  · obtain rfl := List.mem_singleton.mp he
    exact (ht.2 x hx).2
  · contradiction

theorem states_budget {k b : ℕ} (hk : k ≤ b) : csize (allStates k) ≤ Q (b+1) := by
  have h : allStates k ∈ (List.range (b+1)).map allStates :=
    List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩
  exact (csize_le_of_mem h).trans ((csize_univ _).trans (univBound_le_Q _))

/-- A leaf spends at most one bit per bag pair. Each fork spends two bits
along a branch, independently of how many rows expansion creates. -/
theorem fits_routed (w : Matrix) (s : Schedule ℕ) (g : Graph) {b n : ℕ}
    (hs : s.Fits b n) :
    Binary.Fits (Q (b+1)) (csize w + 2 + b*b + 2*n) (routed w s g) := by
  induction s generalizing g n with
  | tip a =>
    rw [Schedule.Fits] at hs
    have hu := states_budget hs.1
    let es := (a ×ˢ a).filter fun e => entry g e.1 e.2
    have he : es.reverse.length ≤ b*b := by
      rw [List.length_reverse]
      apply (List.length_filter_le _ _).trans
      rw [List.length_product]
      exact Nat.mul_le_mul hs.1 hs.1
    rw [routed,table,List.foldr_eq_foldl_reverse]
    exact (fits_push (w,allStates a.length,a) es.reverse hu (le_refl (csize w + 2))
      (fits_start hu)).mono (by omega)
  | fork a l s t ih jh =>
    rw [Schedule.Fits] at hs
    obtain ⟨ha,i,j,rfl,hi,hj⟩ := hs
    have hu := states_budget ha
    have left := fits_transfer hu (fits_start hu) (ih (routeMatrix g l true) hi)
      a s.root (allCodes a.length)
    have right := jh (routeMatrix g l false) hj
    let m := csize w + 2 + b*b + 2*(i+j) + 1
    rw [routed]
    exact (fits_transfer hu (left.mono (r := m) (by unfold m; omega))
      (right.mono (by unfold m; omega)) a t.root (allCodes a.length)).mono (by unfold m; omega)

def listBudget (n d : ℕ) := n*d+n+1

theorem listBudget_bound {α : Type} [Code α] {xs : List α} {n d : ℕ}
    (hl : xs.length ≤ n) (h : ∀ x ∈ xs, csize x ≤ d) :
    csize xs ≤ listBudget n d := by
  rw [csize_list]
  exact Nat.succ_le_succ (Nat.add_le_add ((sum_map_le_of_mem h).trans
    (Nat.mul_le_mul_right d hl)) hl)

def tagBudget (n d : ℕ) := listBudget n (listBudget n (3*(n*n+d+2)+1))

theorem tagged_size (n : ℕ) (r : Matrix) :
    csize (tagged n r) ≤ tagBudget n (csize r) := by
  apply listBudget_bound (by simp [tagged])
  intro row hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  apply listBudget_bound (by simp)
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  have hw : (weight r (i,j)).length ≤ csize r + 2 :=
    (length_le_csize _).trans ((csize_getD_nil _ _).trans (Nat.succ_le_succ (csize_getD_nil _ _)))
  apply (csize_bools _).trans
  have hd : (decisions n).length = n*n := by
    change (List.range n ×ˢ List.range n).length = _
    simp [List.length_product]
  simp only [tag, List.length_append, List.length_map, hd]
  omega

theorem plan_size (p : Poset) (k : ℕ) (r : Matrix)
    (hw : TreewidthLE (Covers p.code.rel) k) :
    let P := p.code
    let b := 5*(k+1)+1
    let u := Q (b+1)
    let m := tagBudget P.N (csize r) + 2 + b*b + 2*P.N
    let g := coverRows P
    csize (table (weight (tagged P.N r)) (plan (List.range P.N) g k) (entry g)) ≤
      u * (u + 3*m + 2) + u + 1 := by
  obtain ⟨⟨n,hn,hs⟩,_⟩ := optimize_correct p k r hw
  have hf := fits_routed (tagged p.code.N r) _ (coverRows p.code) hs
  rw [routed_eq] at hf
  have ht := tagged_size p.code.N r
  exact (hf.mono (r := tagBudget p.code.N (csize r) + 2 +
    (5*(k+1)+1)*(5*(k+1)+1) + 2*p.code.N) (by omega)).size

end HasseJump.Frontier.Transfer
