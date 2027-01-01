import MathProofs.DyadicRank.StoredFastLoopScan

/-! Collect the candidate and hit counts together with the number of
inspected targets. A batch with no candidates is still a batch. -/
namespace DyadicRank.StoredBit.FastLoop

structure Level where
  sizes : List (ℕ × ℕ)
  seen : ℕ

def empty : Level := ⟨[],0⟩
def join (u v : Level) : Level := ⟨u.sizes ++ v.sizes, u.seen + v.seen⟩
def one (a : ℕ) (b : Scan) : Level := ⟨[(a,b.keys.length)], b.seen⟩

structure Bounds (r : ℕ) (N : Rows) (xs : List ℕ) (u : Level) : Prop where
  cap : ∀ x ∈ u.sizes, x.1 ≤ 2*r
  count : u.sizes.length ≤ xs.length
  candidates : (u.sizes.map Prod.fst).sum ≤ xs.length
  scanned : u.seen ≤ volume N xs
  hits : (u.sizes.map Prod.snd).sum ≤ u.seen

variable {r : ℕ} {N : Rows} {xs ys : List ℕ} {u v : Level}

theorem empty_bounds (r : ℕ) (N : Rows) (xs : List ℕ) : Bounds r N xs empty := by
  constructor <;> simp [empty]

theorem Bounds.append (h : Bounds r N xs u) (k : Bounds r N ys v) :
    Bounds r N (xs ++ ys) (join u v) := by
  constructor
  · intro x hx
    exact (List.mem_append.mp hx).elim (h.cap x) (k.cap x)
  · simp only [join, List.length_append]
    exact Nat.add_le_add h.count k.count
  · simp only [join, List.length_append, List.map_append, List.sum_append]
    exact Nat.add_le_add h.candidates k.candidates
  · rw [volume_append]
    exact Nat.add_le_add h.scanned k.scanned
  · simp only [join, List.map_append, List.sum_append]
    exact Nat.add_le_add h.hits k.hits

theorem one_bounds (t : Shore) (hp : 0 < xs.length)
    (hm : smaller N ys xs) (hw : ys.length ≤ 2*r) :
    Bounds r N xs (one ys.length (inspect N t ys.length ys 0)) := by
  obtain ⟨he,hl⟩ := inspect_size N t ys.length ys 0
  constructor
  · intro x hx
    change x ∈ [(ys.length, (inspect N t ys.length ys 0).keys.length)] at hx
    rw [List.mem_singleton.mp hx]
    exact hw
  · exact hp
  · simp only [one, List.map_singleton, List.sum_singleton]
    exact hm.1
  · exact he.trans_le hm.2
  · simp only [one, List.map_singleton, List.sum_singleton]
    exact hl

/-- Read the pool identifier and two boundaries per row, then every
target. Write one key for each hit. -/
def support (u : Level) :=
  3 * (u.sizes.map Prod.fst).sum + u.seen + (u.sizes.map Prod.snd).sum

theorem Bounds.support_le (h : Bounds r N xs u) :
    support u ≤ 3 * xs.length + 2 * volume N xs := by
  have := h.candidates
  have := h.scanned
  have := h.hits
  unfold support
  omega

end DyadicRank.StoredBit.FastLoop
