import MathProofs.Erdos151.RamseyCatalogHigh115

/-! One independent set of columns and one selection of rows can reject
many packs at once. A set bit in their 8 by 25 rectangle would be a hit.
Only one direction of the packed bit representation is needed. -/
namespace Erdos151.Misses115
open ActiveCuts.RowMasks ActiveCuts.RowMasks.CutSearch Catalog115

def seek (g : List ℕ) (x q : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, _, s => a == x && s == q
  | k+1, a, b, s =>
    if x.testBit k then
      !b.testBit k && seek g x q k (a ||| 2^k) ((b ||| 2^k) ||| g.getD k 0) (s+1)
    else seek g x q k a b s

variable {g xs : List ℕ} {x q k a b s : ℕ}

theorem seek_mem (ok : seek g x q k a b s = true) : (x,q) ∈ walk false g k a b s := by
  induction k generalizing a b s with
  | zero =>
    simp only [seek,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    simp [walk]
  | succ k ih =>
    rw [walk,List.mem_append]
    rw [seek] at ok
    split at ok
    · obtain ⟨free,rest⟩ := Bool.and_eq_true_iff.mp ok
      right
      rw [ite_eq_right (by simpa using free : b.testBit k ≠ true)]
      exact ih rest
    exact .inl (ih ok)

def code : List ℕ → ℕ
  | [] => 0
  | y::ys => y ||| (code ys <<< 25)

def rectangle (z : ℕ) : List Bool → ℕ
  | [] => 0
  | i::is => (if i then z else 0) ||| (rectangle z is <<< 25)

private theorem split {y z u v : ℕ} (zero :
    (y ||| (u <<< 25)) &&& (z ||| (v <<< 25)) = 0) : y &&& z = 0 ∧ u &&& v = 0 := by
  constructor
  · by_contra ne
    obtain ⟨i,p⟩ := Nat.exists_testBit_of_ne_zero ne
    rw [Nat.testBit_and,Bool.and_eq_true] at p
    have h := congrArg (fun n : ℕ => n.testBit i) zero
    simp [p.1,p.2] at h
  by_contra ne
  obtain ⟨i,p⟩ := Nat.exists_testBit_of_ne_zero ne
  rw [Nat.testBit_and,Bool.and_eq_true] at p
  have h := congrArg (fun n : ℕ => n.testBit (i+25)) zero
  simp [p.1,p.2] at h

theorem lower {is : List Bool} (same : is.length = xs.length)
    (zero : code xs &&& rectangle x is = 0) :
    (is.filter id).length ≤ (xs.filter fun y => x &&& y == 0).length := by
  induction is generalizing xs with
  | nil => simp
  | cons i is ih =>
    cases xs with
    | nil => simp at same
    | cons y ys =>
      rw [code,rectangle] at zero
      obtain ⟨h,t⟩ := split zero
      have bound := ih (by simpa using same) t
      cases i with
      | false =>
        simp only [List.filter_cons,Bool.false_eq_true,id_eq,ite_false]
        split
        · exact Nat.le_succ_of_le bound
        exact bound
      | true =>
        have hit : x &&& y = 0 := by rw [Nat.and_comm]; exact h
        simpa [hit] using bound

structure Block where
  table : List ℕ
  columns : ℕ
  size : ℕ
  flags : List Bool
  keys : List ℕ

def Block.check (t : Block) :=
  seek t.table t.columns t.size t.table.length 0 0 0 &&
    decide (8 < t.size + (t.flags.filter id).length) &&
    t.keys.all fun m => m &&& rectangle t.columns t.flags == 0

def Listed (blocks : List Block) (g xs : List ℕ) :=
  ∃ t ∈ blocks, t.table = g ∧ t.flags.length = xs.length ∧ code xs ∈ t.keys

theorem fails {blocks : List Block} (ok : blocks.all Block.check = true)
    (m : Listed blocks g xs) : respects g 7 xs = false := by
  obtain ⟨t,i,rfl,same,key⟩ := m
  obtain ⟨p,c⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ i)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp p
  have mem : (t.columns,t.size) ∈ allRows t.table := seek_mem a
  have lt : 8 < t.size + (t.flags.filter id).length := of_decide_eq_true b
  have low := lower (x := t.columns) same (eq_of_beq (List.all_eq_true.mp c _ key))
  apply Bool.eq_false_iff.mpr
  intro yes
  have cap : t.size + (xs.filter fun y => t.columns &&& y == 0).length ≤ 8 :=
    of_decide_eq_true (List.all_eq_true.mp yes _ mem)
  omega

end Erdos151.Misses115
