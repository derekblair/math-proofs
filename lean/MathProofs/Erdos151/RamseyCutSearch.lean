import MathProofs.Erdos151.RamseyRowCheck

/-! A search for the independent rows of a rooted extension.
Keep multiplicities, choose a shortest remaining row first and break
ties by its mask. Prune by the edge budget and by pairwise misses.
At a leaf check all independent sets, including the smaller ones. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.CutSearch

structure Pick where
  bits : ℕ
  size : ℕ
  hits : ℕ

def follows (x y : Pick) : Bool :=
  (x.hits &&& y.hits == 0) &&
    decide (x.size < y.size ∨ (x.size = y.size ∧ x.bits ≤ y.bits))

def chooseRows (k : ℕ) : ℕ → ℕ → List Pick → List (List ℕ)
  | 0, _, _ => [[]]
  | d+1, t, pool => pool.flatMap fun x =>
      if (d+1)*x.size ≤ t ∧ t ≤ x.size + d*k then
        (chooseRows k d (t-x.size) (pool.filter (follows x))).map (x.bits :: ·)
      else []

def largest (g : List ℕ) (k : ℕ) := (allRows g).filter fun z => z.2 == k

def pick (g : List ℕ) (k : ℕ) (z : ℕ × ℕ) : Pick :=
  ⟨z.1,z.2,signatureAt k z.1 (largest g k)⟩

def candidates (g : List ℕ) (k d t : ℕ) :=
  chooseRows k d t ((allRows g).map (pick g k))

def passes (tests : List (ℕ × ℕ)) (k : ℕ) (xs : List ℕ) : Bool :=
  tests.all fun z =>
    decide (z.2 + (xs.filter fun a => z.1 &&& a == 0).length ≤ k+1)

def respects (g : List ℕ) (k : ℕ) (xs : List ℕ) : Bool :=
  passes (allRows g) k xs

def completions (g : List ℕ) (k d t : ℕ) :=
  (candidates g k d t).filter (respects g k)

/-- For a coverage proof it suffices to number a superset of the completions.
Require both the mask and its size to occur in the independent-set search. -/
def validTests (g : List ℕ) (tests : List (ℕ × ℕ)) : Bool :=
  tests.all fun z => decide (z ∈ allRows g)

def screened (g : List ℕ) (k d t : ℕ) (tests : List (ℕ × ℕ)) :=
  (candidates g k d t).filter (passes tests k)

theorem mem_screened {g xs : List ℕ} {k d t : ℕ} {tests : List (ℕ × ℕ)}
    (sub : validTests g tests = true) (mem : xs ∈ completions g k d t) :
    xs ∈ screened g k d t tests := by
  unfold completions at mem
  obtain ⟨i,ok⟩ := List.mem_filter.mp mem
  unfold respects passes at ok
  unfold validTests at sub
  unfold screened
  refine List.mem_filter.mpr ⟨i,?_⟩
  unfold passes
  apply List.all_eq_true.mpr
  intro z j
  exact List.all_eq_true.mp ok z (of_decide_eq_true (List.all_eq_true.mp sub z j))

/- A zero upper endpoint denotes the unbounded final interval. The
partition only controls the first choice. A suffix may still use the
entire compatible pool, including the first mask itself. -/
def Between (ls : List (List ℕ)) (P : List ℕ → Prop) (lo hi : ℕ) : Prop :=
  ∀ xs ∈ ls, lo ≤ xs.headD 0 → (hi = 0 ∨ xs.headD 0 < hi) → P xs

theorem Between.join {ls : List (List ℕ)} {P : List ℕ → Prop} {lo mid hi : ℕ}
    (a : Between ls P lo mid) (b : Between ls P mid hi) : Between ls P lo hi := by
  intro ys m left right
  rcases lt_or_ge (ys.headD 0) mid with lt|ge
  · exact a ys m left (.inr lt)
  exact b ys m ge right

theorem Between.empty {ls : List (List ℕ)} (a : Between ls (fun _ => False) 0 0) :
    ls = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun xs i => a xs i (Nat.zero_le _) (.inl rfl)

def chunk (g : List ℕ) (k d t lo hi : ℕ) (tests : List (ℕ × ℕ)) :=
  let pool := (allRows g).map (pick g k)
  let first := pool.filter fun x => decide (lo ≤ x.bits ∧ (hi = 0 ∨ x.bits < hi))
  (first.flatMap fun x =>
    if (d+1)*x.size ≤ t ∧ t ≤ x.size + d*k then
      (chooseRows k d (t-x.size) (pool.filter (follows x))).map (x.bits :: ·)
    else []).filter (passes tests k)

theorem mem_chunk {g : List ℕ} {k d t lo hi : ℕ} {tests : List (ℕ × ℕ)}
    (sub : validTests g tests = true) :
    Between (completions g k (d+1) t) (fun ys => ys ∈ chunk g k d t lo hi tests) lo hi := by
  intro ys m left right
  have hit := mem_screened sub m
  unfold screened candidates at hit
  obtain ⟨mem,pass⟩ := List.mem_filter.mp hit
  rw [chooseRows,List.mem_flatMap] at mem
  obtain ⟨a,i,tail⟩ := mem
  unfold chunk
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a,?_,tail⟩,pass⟩
  split at tail
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp tail
    exact List.mem_filter.mpr ⟨i,decide_eq_true ⟨left,right⟩⟩
  exact (List.not_mem_nil tail).elim

theorem empty_chunk {g : List ℕ} {k d t lo hi : ℕ} {tests : List (ℕ × ℕ)}
    (sub : validTests g tests = true) (ok : chunk g k d t lo hi tests = []) :
    Between (completions g k (d+1) t) (fun _ => False) lo hi := by
  intro ys m left right
  have hit := mem_chunk (lo := lo) (hi := hi) sub ys m left right
  rw [ok] at hit
  exact List.not_mem_nil hit

noncomputable section
open scoped Classical
variable {V : Type*} {W : Finset V} {k d t : ℕ} {pool : List Pick}

/-- The remaining pool can contain several rows with the same mask.
Only the vertices selecting them must be different. -/
theorem chooseRows_complete (p : V → Pick) (num : W.card = d)
    (budget : (∑ w ∈ W, (p w).size) = t)
    (mem : ∀ w ∈ W, p w ∈ pool)
    (bound : ∀ w ∈ W, (p w).size ≤ k)
    (apart : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → (p x).hits &&& (p y).hits = 0) :
    ∃ ws : List V, ws.Nodup ∧ ws.toFinset = W ∧
      ws.map (fun w => (p w).bits) ∈ chooseRows k d t pool := by
  induction d generalizing W t pool with
  | zero =>
    exact ⟨[],by simp,by simp [card_eq_zero.mp num],by simp [chooseRows]⟩
  | succ d ih =>
    obtain ⟨a,i,least⟩ := exists_min_image W (fun w => (p w).size) (card_pos.mp (by omega))
    let F := W.filter fun w => (p w).size = (p a).size
    obtain ⟨x,j,tie⟩ := exists_min_image F (fun w => (p w).bits) ⟨a,mem_filter.mpr ⟨i,rfl⟩⟩
    change x ∈ W.filter (fun w => (p w).size = (p a).size) at j
    obtain ⟨m,e⟩ := mem_filter.mp j
    have low (w) (u : w ∈ W) : (p x).size ≤ (p w).size := e.le.trans (least w u)
    have left : (W.erase x).card = d := by rw [card_erase_of_mem m,num,Nat.add_sub_cancel]
    have next (w) (u : w ∈ W.erase x) : p w ∈ pool.filter (follows (p x)) := by
      obtain ⟨ne,r⟩ := mem_erase.mp u
      apply List.mem_filter.mpr
      refine ⟨mem w r,?_⟩
      unfold follows
      rw [Bool.and_eq_true,decide_eq_true_eq]
      refine ⟨by simp [apart x m w r ne.symm],?_⟩
      rcases (low w r).eq_or_lt with eq | lt
      · exact .inr ⟨eq,tie w (mem_filter.mpr ⟨r,eq.symm.trans e⟩)⟩
      exact .inl lt
    have lower := sum_le_sum low
    rw [sum_const,smul_eq_mul,num,budget] at lower
    have upper := sum_le_sum (s := W.erase x) fun w u => bound w (mem_erase.mp u).2
    rw [sum_const,smul_eq_mul,left] at upper
    rw [← add_sum_erase _ _ m] at budget
    obtain ⟨ws,nd,allW,ok⟩ := ih left
      (show (∑ w ∈ W.erase x, (p w).size) = t-(p x).size by omega) next
      (fun w u => bound w (mem_erase.mp u).2)
      (fun y u z v => apart y (mem_erase.mp u).2 z (mem_erase.mp v).2)
    have fresh : x ∉ ws := by
      intro hx
      have h : x ∈ ws.toFinset := List.mem_toFinset.mpr hx
      rw [allW] at h
      exact (mem_erase.mp h).1 rfl
    refine ⟨x :: ws,List.nodup_cons.mpr ⟨fresh,nd⟩,by simp [allW,m],?_⟩
    rw [chooseRows,List.mem_flatMap]
    refine ⟨p x,mem x m,?_⟩
    rw [ite_eq_left (And.intro lower (show t ≤ (p x).size + d*k by omega))]
    exact List.mem_map.mpr ⟨_,ok,rfl⟩

end
end Erdos151.ActiveCuts.RowMasks.CutSearch
