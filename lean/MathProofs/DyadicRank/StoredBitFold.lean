import MathProofs.DyadicRank.StoredBitStreamValid
import MathProofs.DyadicRank.StoredBitMixDelivery

/-! In the bit trace a single fresh zero pair suffices to start the
sum. Use an actual affine record for each partition, even when the
signed multiplier vanishes in the current characteristic. -/
namespace DyadicRank.StoredBit.Stream
open StoredUniform
variable {q : ℕ}

structure BatchCode (q : ℕ) where
  code : Code (ZMod q)
  out : ℕ

def addTerm (s : BatchCode q) (y : ℕ) (c : ZMod q) : BatchCode q :=
  ⟨.gate ⟨0, s.out, y, some c⟩ :: s.code, cursor s.code + 4⟩

def total (t : Code (ZMod q)) (src : List ℕ → ℕ) : List (List ℕ) → BatchCode q
  | [] => ⟨.leaf 0 0 :: t, cursor t⟩
  | a :: as => addTerm (total t src as) (src a) (Mix.mu (ZMod q) a)

theorem add_mark (s : BatchCode q) (i y : ℕ) (c : ZMod q) :
    mark i (addTerm s y c).code (addTerm s y c).out =
      mark i s.code s.out + c * mark i s.code y := by
  simp [addTerm, mark, dst, diff, recOf, differential, gains, mul_comm]

theorem total_cost (t : Code (ZMod q)) (src : List ℕ → ℕ) (ws : List (List ℕ)) :
    cursor (total t src ws).code = cursor t + 2 + 6 * ws.length := by
  induction ws with
  | nil => simp [total, cursor, dst]
  | cons a as ih =>
    simp only [total, addTerm, cursor, dst, List.length_cons, ih]
    omega

theorem total_spec (t : Code (ZMod q)) (src : List ℕ → ℕ) (ws : List (List ℕ)) (i : ℕ)
    (h : legal t) (hi : i ∈ leaves t) (hs : ∀ a ∈ ws, src a ∈ live t) :
    let s := total t src ws
    legal s.code ∧ i ∈ leaves s.code ∧ s.out ∈ live s.code ∧
      (∀ x ∈ live t, x ∈ live s.code ∧ mark i s.code x = mark i t x) ∧
      mark i s.code s.out = (ws.map fun a => Mix.mu (ZMod q) a * mark i t (src a)).sum := by
  induction ws with
  | nil =>
    refine ⟨h, Finset.mem_insert_of_mem hi, Finset.mem_insert_self _ _,
      fun _ hx => ⟨Finset.mem_insert_of_mem hx, old_mark hx _ i⟩, ?_⟩
    simp [total, mark, diff, dst]
  | cons a as ih =>
    obtain ⟨hl, hm, ho, hp, hd⟩ := ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    obtain ⟨hy, he⟩ := hp _ (hs a List.mem_cons_self)
    refine ⟨⟨hl, ho, hy⟩, hm, Finset.mem_insert_self _ _, ?_, ?_⟩
    · intro x hx
      obtain ⟨hx', hv⟩ := hp x hx
      exact ⟨Finset.mem_insert_of_mem hx', (old_mark hx' _ i).trans hv⟩
    · rw [total, add_mark, hd, he, List.map_cons, List.sum_cons, add_comm]

theorem total_distinct (t : Code (ZMod q)) (src : List ℕ → ℕ) (p i : ℕ) (ts : Mix.Terms)
    (ht : ∀ a ∈ ts, a.1.length = p) (h : legal t) (hi : i ∈ leaves t)
    (hs : ∀ a ∈ partitions p, src a ∈ live t ∧ mark i t (src a) = Mix.branch (ZMod q) ts a) :
    let s := total t src (partitions p)
    legal s.code ∧ i ∈ leaves s.code ∧ s.out ∈ live s.code ∧
      mark i s.code s.out = (Mix.distinctSum ts : ZMod q) := by
  obtain ⟨hl, hm, ho, -, hd⟩ := total_spec t src (partitions p) i h hi (fun a ha => (hs a ha).1)
  refine ⟨hl, hm, ho, hd.trans ?_⟩
  rw [← Mix.weighted_sum (ZMod q) p ts ht]
  exact congrArg List.sum (List.map_congr_left fun a ha =>
    congrArg (Mix.mu (ZMod q) a * ·) (hs a ha).2)

end DyadicRank.StoredBit.Stream
