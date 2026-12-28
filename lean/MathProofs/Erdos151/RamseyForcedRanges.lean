import MathProofs.Erdos151.RamseyForcedScreen

/-! Remove a row excluded by the extra tests, if any. Subdivide
heavy intervals by subsequent masks, limiting both comparisons
and the number of tuples subject to the final tests. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch

def permit (r a : ℕ) : Bool := r == 0 || a != r

private theorem thin_within {r d t : ℕ} {xs : List ℕ} {pool : List Pick}
    (m : xs ∈ within d t pool) (ok : ∀ a ∈ xs, permit r a = true) :
    xs ∈ within d t (pool.filter fun p => permit r p.bits) := by
  induction d generalizing xs t pool with
  | zero => simpa only [within] using m
  | succ d ih =>
    rw [within,List.mem_flatMap] at m
    obtain ⟨x,i,u⟩ := m
    split at u
    next flag =>
      obtain ⟨ys,j,rfl⟩ := List.mem_map.mp u
      rw [within,List.mem_flatMap]
      refine ⟨x,List.mem_filter.mpr ⟨i,ok _ (List.mem_cons_self ..)⟩,?_⟩
      rw [if_pos flag]
      refine List.mem_map.mpr ⟨ys,?_,rfl⟩
      have go := ih j (fun y n => ok y (List.mem_cons_of_mem _ n))
      simpa only [List.filter_filter,Bool.and_comm] using go
    exact (List.not_mem_nil u).elim

def scanIntervals : ℕ → ℕ → List Pick → List (ℕ × ℕ) → List (List ℕ)
  | 0, _, _, _ => [[]]
  | d+1, t, pool, [] => within (d+1) t pool
  | d+1, t, pool, b :: bs =>
    let first := pool.filter fun x => decide (b.1 ≤ x.bits ∧ (b.2 = 0 ∨ x.bits < b.2))
    first.flatMap fun x =>
      if (d+1)*x.size ≤ t then
        (scanIntervals d (t-x.size) (pool.filter (follows x)) bs).map (x.bits :: ·)
      else []

def Fits : List (ℕ × ℕ) → List ℕ → Prop
  | [], _ => True
  | b :: bs, xs =>
    b.1 ≤ xs.headD 0 ∧ (b.2 = 0 ∨ xs.headD 0 < b.2) ∧ Fits bs xs.tail

variable {bounds : List (ℕ × ℕ)} {g xs : List ℕ} {r lo mid hi : ℕ}

private theorem scan_mem {d t : ℕ} {pool : List Pick}
    (m : xs ∈ within d t pool) (fits : Fits bounds xs) :
    xs ∈ scanIntervals d t pool bounds := by
  induction d generalizing xs t pool bounds with
  | zero => simpa only [within,scanIntervals] using m
  | succ d ih =>
    cases bounds with
    | nil => rw [scanIntervals]; exact m
    | cons b bs =>
      rw [within,List.mem_flatMap] at m
      obtain ⟨x,i,u⟩ := m
      split at u
      next flag =>
        obtain ⟨ys,j,rfl⟩ := List.mem_map.mp u
        rw [Fits] at fits
        rw [scanIntervals]
        refine List.mem_flatMap.mpr ⟨x,?_,?_⟩
        · exact List.mem_filter.mpr ⟨i,decide_eq_true ⟨fits.1,fits.2.1⟩⟩
        rw [if_pos flag]
        exact List.mem_map.mpr ⟨ys,ih j fits.2.2,rfl⟩
      exact (List.not_mem_nil u).elim

private theorem Fits.split (m : Fits (bounds ++ [(lo,hi)]) xs) (mid : ℕ) :
    Fits (bounds ++ [(lo,mid)]) xs ∨ Fits (bounds ++ [(mid,hi)]) xs := by
  induction bounds generalizing xs with
  | nil =>
    simp only [List.nil_append,Fits] at m ⊢
    rcases lt_or_ge (xs.headD 0) mid with lt|ge
    · exact .inl ⟨m.1,.inr lt,trivial⟩
    exact .inr ⟨ge,m.2⟩
  | cons b bs ih =>
    simp only [List.cons_append,Fits] at m ⊢
    rcases ih m.2.2 with l|h
    · exact .inl ⟨m.1,m.2.1,l⟩
    exact .inr ⟨m.1,m.2.1,h⟩

private theorem Fits.pad (m : Fits bounds xs) : Fits (bounds ++ [(0,0)]) xs := by
  induction bounds generalizing xs with
  | nil =>
    simp only [List.nil_append,Fits]
    exact ⟨Nat.zero_le _,.inl rfl,trivial⟩
  | cons b bs ih =>
    simp only [List.cons_append,Fits] at m ⊢
    exact ⟨m.1,m.2.1,ih m.2.2⟩

/-- The most recent interval is at the head of the stack. -/
def screenChunk (g : List ℕ) (r : ℕ) (stack : List (ℕ × ℕ)) (lo hi : ℕ) :=
  let pool := ((choices g true).map (charged g 6 true)).filter fun x => permit r x.bits
  (scanIntervals 7 38 pool (stack.reverse ++ [(lo,hi)])).filter (respects g 6)

def ForceSplit (g : List ℕ) (stack : List (ℕ × ℕ)) (lo hi : ℕ) : Prop :=
  ∀ ys ∈ survivors g 6 7 38 true, Fits (stack.reverse ++ [(lo,hi)]) ys →
    costly g 6 38 ys = true

theorem ForceSplit.join (a : ForceSplit g bounds lo mid) (b : ForceSplit g bounds mid hi) :
    ForceSplit g bounds lo hi := by
  intro ys m fits
  exact (Fits.split fits mid).elim (a ys m) (b ys m)

theorem ForceSplit.finish (a : ForceSplit g ((lo,hi) :: bounds) 0 0) :
    ForceSplit g bounds lo hi := by
  intro ys m fits
  apply a ys m
  rw [List.reverse_cons]
  exact Fits.pad fits

theorem ForceSplit.first (a : ForceSplit g [] lo hi) :
    Between (survivors g 6 7 38 true) (fun ys => costly g 6 38 ys = true) lo hi :=
  fun ys m l h => a ys m ⟨l,h,trivial⟩

theorem costly_screen (guard : r = 0 ∨ extraCheck g r = true)
    (ok : (screenChunk g r bounds lo hi).all (costly g 6 38) = true) :
    ForceSplit g bounds lo hi := by
  intro ys m fits
  apply List.all_eq_true.mp ok ys
  have allowed (x) (i : x ∈ ys) : permit r x = true := by
    rcases guard with e|test
    · simp [permit,e]
    have ne : x ≠ r := by
      intro eq
      exact extra_absent test m (eq ▸ i)
    simp [permit,ne]
  unfold survivors at m
  obtain ⟨orig,pass⟩ := List.mem_filter.mp m
  unfold screenChunk
  exact List.mem_filter.mpr ⟨scan_mem (thin_within orig allowed) fits,pass⟩

end Erdos151.ActiveCuts.RowMasks.CutSearch
