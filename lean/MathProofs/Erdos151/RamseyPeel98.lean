import MathProofs.Erdos151.RamseyNarrow97

/-! At a removed row the remaining compatible partners are covered
by at most six bit positions. Each position can pay for at most one
of the seven partners, even if rows are allowed to repeat. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97.Peel98

abbrev Steps := List (ℕ × List ℕ)

def bits : List ℕ → ℕ
  | [] => 0
  | i :: is => 2^i ||| bits is

def sweep (tag : ℕ → ℕ) (keep : List ℕ) : Steps → Bool
  | [] => true
  | (x,w) :: rest =>
    let m := tag x ||| bits w
    decide (w.length ≤ 6) &&
    (((x,w) :: rest).all fun p => m &&& tag p.1 != 0) &&
    (keep.all fun y => m &&& tag y != 0) &&
    sweep tag keep rest

variable {xs w keep g : List ℕ} {tag : ℕ → ℕ} {ps : Steps}

def Apart (tag : ℕ → ℕ) (x y : ℕ) : Prop := tag x &&& tag y = 0

private theorem flip {x y : ℕ} (h : Apart tag x y) : Apart tag y x := by
  unfold Apart at *
  rwa [Nat.and_comm]

private theorem apart {d t : ℕ} {pool : List Pick}
    (u : xs ∈ within d t pool) (sig : ∀ p ∈ pool, p.hits = tag p.bits) :
    xs.Pairwise (Apart tag) := by
  induction d generalizing t pool xs with
  | zero =>
    obtain rfl := List.mem_singleton.mp u
    exact .nil
  | succ d ih =>
    rw [within,List.mem_flatMap] at u
    obtain ⟨p,i,h⟩ := u
    split at h
    · obtain ⟨ys,j,rfl⟩ := List.mem_map.mp h
      refine List.pairwise_cons.mpr ⟨?_,ih j fun z k => sig z (List.mem_filter.mp k).1⟩
      intro y k
      obtain ⟨q,l,rfl⟩ := (within_members j).2 _ k
      obtain ⟨a,b⟩ := List.mem_filter.mp l
      have eq := eq_of_beq (Bool.and_eq_true_iff.mp b).1
      rw [sig p i,sig q a] at eq
      exact eq
    exact (List.not_mem_nil h).elim

private theorem capacity (sep : xs.Pairwise (Apart tag))
    (hit : ∀ x ∈ xs, bits w &&& tag x ≠ 0) : xs.length ≤ w.length := by
  induction w generalizing xs with
  | nil =>
    cases xs with
    | nil => exact le_rfl
    | cons x xs => exact (hit x (List.mem_cons_self ..) (Nat.zero_and _)).elim
  | cons i is ih =>
    have tail (x : ℕ) (j : x ∈ xs) (miss : (tag x).testBit i ≠ true) :
        bits is &&& tag x ≠ 0 := by
      have e : 2^i &&& tag x = 0 := by
        apply Nat.eq_of_testBit_eq
        intro k
        by_cases eq : i = k
        · subst k; simp [miss]
        simp [eq]
      have u := hit x j
      rwa [bits,Nat.and_or_distrib_right,e,Nat.zero_or] at u
    by_cases any : ∃ x ∈ xs, (tag x).testBit i = true
    · obtain ⟨x,j,used⟩ := any
      obtain ⟨first,others⟩ := List.pairwise_cons.mp
        (((List.perm_cons_erase j).pairwise_iff flip).mp sep)
      have le := ih others (by
        intro y k
        apply tail _ (List.mem_of_mem_erase k)
        intro u
        have e : tag x &&& tag y = 0 := first y k
        have := congrArg (fun n : ℕ => n.testBit i) e
        simp [used,u] at this)
      rw [List.length_erase_of_mem j] at le
      rw [List.length_cons]
      omega
    have le := ih sep (fun x j => tail x j fun k => any ⟨x,j,k⟩)
    exact le.trans (Nat.le_succ _)

theorem restrict (len : xs.length = 8) (sep : xs.Pairwise (Apart tag))
    (pool : xs ⊆ ps.map Prod.fst ++ keep) (ok : sweep tag keep ps = true) : xs ⊆ keep := by
  induction ps with
  | nil => exact pool
  | cons p ps ih =>
    obtain ⟨x,w⟩ := p
    rw [sweep] at ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨small,rows⟩,last⟩,rest⟩ := ok
    have out : x ∉ xs := by
      intro i
      obtain ⟨first,others⟩ := List.pairwise_cons.mp
        (((List.perm_cons_erase i).pairwise_iff flip).mp sep)
      have le := capacity (w := w) others (by
        intro y j
        have cross : (tag x ||| bits w) &&& tag y ≠ 0 := by
          rcases List.mem_append.mp (pool (List.mem_of_mem_erase j)) with early|late
          · obtain ⟨p,k,rfl⟩ := List.mem_map.mp early
            exact bne_iff_ne.mp (List.all_eq_true.mp rows p k)
          exact bne_iff_ne.mp (List.all_eq_true.mp last y late)
        rw [Nat.and_or_distrib_right,show tag x &&& tag y = 0 from first y j,
          Nat.zero_or] at cross
        exact cross)
      rw [List.length_erase_of_mem i,len] at le
      omega
    apply ih _ rest
    intro y j
    rcases List.mem_cons.mp (pool j) with rfl|k
    · exact (out j).elim
    exact k

/-- Binary partition in decreasing order of significance. Only
coverage is needed, even for inputs wider than the chosen width. -/
def arrange : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | k+1, xs =>
    if xs.isEmpty then [] else
    arrange k (xs.filter fun x => !(x.testBit k)) ++
      arrange k (xs.filter fun x => x.testBit k)

theorem subset (k : ℕ) (ys : List ℕ) : arrange k ys ⊆ ys := by
  induction k generalizing ys with
  | zero => exact List.Subset.refl _
  | succ k ih =>
    intro x i
    rw [arrange] at i
    split at i
    · exact (List.not_mem_nil i).elim
    rw [List.mem_append] at i
    rcases i with a|b
    · exact (List.mem_filter.mp (ih _ a)).1
    exact (List.mem_filter.mp (ih _ b)).1

theorem narrow
    (sig : ∀ x ∈ (rows g).map Prod.fst, signatureAt 7 x (largest g 7) = tag x)
    (order : arrange 25 (ps.map Prod.fst ++ keep) = (rows g).map Prod.fst)
    (ok : sweep tag keep ps = true) (m : xs ∈ Pairs g) : xs ∈ shortPairs g keep := by
  unfold Pairs at m
  obtain ⟨len,members⟩ := within_members m
  have sep := apart (tag := tag) m (by
    intro p i
    obtain ⟨r,j,rfl⟩ := List.mem_map.mp i
    exact sig r.1 (List.mem_map.mpr ⟨r,j,rfl⟩))
  have sub : xs ⊆ ps.map Prod.fst ++ keep := by
    intro x i
    obtain ⟨p,j,rfl⟩ := members x i
    obtain ⟨r,k,rfl⟩ := List.mem_map.mp j
    apply subset 25
    rw [order]
    exact List.mem_map.mpr ⟨r,k,rfl⟩
  have shrunk := restrict len sep sub ok
  apply within_shrink m
  intro p j i
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp j
  exact List.mem_map.mpr ⟨r.1,shrunk i,rfl⟩

end Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97.Peel98
