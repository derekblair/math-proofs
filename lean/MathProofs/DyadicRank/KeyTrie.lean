import MathProofs.DyadicRank.Routing

/-! Little-endian identifiers of fixed bit length. Empty branches are
implicit. Reads count nodes inspected and insertions count nodes copied,
including the terminal slot. Keys are vertex IDs, independent of order. -/
namespace DyadicRank.Route

inductive Trie (α : Type) where
  | nil
  | leaf (value : α)
  | fork (lo hi : Trie α)

namespace Trie
variable {α : Type}

def value : Trie α → Option α
  | leaf v => some v
  | _ => none

def lo : Trie α → Trie α
  | fork l _ => l
  | _ => nil

def hi : Trie α → Trie α
  | fork _ r => r
  | _ => nil

def read : ℕ → ℕ → Trie α → Option α × ℕ
  | 0, _, t => (t.value, 1)
  | d+1, k, t =>
    let r := read d (k/2) (if k%2 = 0 then t.lo else t.hi)
    (r.1, r.2+1)

def put : ℕ → ℕ → α → Trie α → Trie α × ℕ
  | 0, _, v, _ => (leaf v, 1)
  | d+1, k, v, t =>
    if k%2 = 0 then
      let a := put d (k/2) v t.lo
      (fork a.1 t.hi, a.2+1)
    else
      let a := put d (k/2) v t.hi
      (fork t.lo a.1, a.2+1)

def size : Trie α → ℕ
  | nil => 0
  | leaf _ => 1
  | fork l r => l.size+r.size+1

@[simp] theorem read_cost (d k : ℕ) (t : Trie α) : (read d k t).2 = d+1 := by
  induction d generalizing k t with
  | zero => rfl
  | succ d ih => simp [read, ih]

@[simp] theorem put_cost (d k : ℕ) (v : α) (t : Trie α) : (put d k v t).2 = d+1 := by
  induction d generalizing k t with
  | zero => rfl
  | succ d ih => by_cases h : k%2 = 0 <;> simp [put, h, ih]

theorem put_size (d k : ℕ) (v : α) (t : Trie α) :
    (put d k v t).1.size ≤ t.size + (put d k v t).2 := by
  rw [put_cost]
  induction d generalizing k t with
  | zero => simp [put, size]
  | succ d ih =>
    have h : t.lo.size + t.hi.size ≤ t.size := by cases t <;> simp [lo, hi, size]
    have hl := ih (k/2) t.lo
    have hr := ih (k/2) t.hi
    by_cases hk : k%2 = 0 <;> simp only [put, hk, ite_true, ite_false, size] <;> omega

@[simp] theorem read_nil (d k : ℕ) : (read d k (nil : Trie α)).1 = none := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => simp [read, lo, hi, ih]

theorem read_put (d k j : ℕ) (v : α) (t : Trie α) (hk : k < 2^d) (hj : j < 2^d) :
    (read d j (put d k v t).1).1 = if j = k then some v else (read d j t).1 := by
  induction d generalizing k j t with
  | zero =>
    rw [pow_zero] at hk hj
    simp [read, put, value, show j = k by omega]
  | succ d ih =>
    rw [pow_succ] at hk hj
    have h (u : Trie α) := ih (k/2) (j/2) u (by omega) (by omega)
    by_cases e : j = k
    · subst j
      by_cases a : k%2 = 0 <;> simp [read, put, a, lo, hi, h]
    · by_cases a : k%2 = 0 <;> by_cases b : j%2 = 0 <;>
        simp [read, put, a, b, lo, hi, h, e] <;> split <;> omega

end Trie

variable {n : ℕ} {α : Type}

def height (n : ℕ) := Nat.clog 2 n

def fetch (t : Trie α) (x : Fin n) := Trie.read (height n) x.val t
def write (t : Trie α) (x : Fin n) (v : α) := Trie.put (height n) x.val v t

@[simp] theorem fetch_write (t : Trie α) (x y : Fin n) (v : α) :
    (fetch (write t x v).1 y).1 = if y = x then some v else (fetch t y).1 := by
  have h : n ≤ 2^height n := Nat.le_pow_clog (by decide) _
  simp only [fetch, write, Trie.read_put _ _ _ _ _ (x.isLt.trans_le h) (y.isLt.trans_le h),
    Fin.val_inj]

@[simp] theorem fetch_empty (x : Fin n) : (fetch (α := α) .nil x).1 = none :=
  Trie.read_nil _ _

@[simp] theorem fetch_cost (t : Trie α) (x : Fin n) :
    (fetch t x).2 = height n+1 := Trie.read_cost _ _ _

@[simp] theorem write_cost (t : Trie α) (x : Fin n) (v : α) :
    (write t x v).2 = height n+1 := Trie.put_cost _ _ _ _

end DyadicRank.Route
