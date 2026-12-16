import MathProofs.DyadicRank.KeyTrie
import MathProofs.DyadicRank.Bits

/-! Scan every raw entry. The key list and dictionary represent the
same set. The list has no duplicates even on unsorted input. -/
namespace DyadicRank.Route
open Finset
variable {n : ℕ}

structure Row (n : ℕ) where
  keys : List (Fin n)
  seen : Trie Unit
  cost : ℕ

def empty (n : ℕ) : Row n := ⟨[], .nil, 0⟩

def member (r : Row n) (x : Fin n) := (fetch r.seen x).1.isSome

def Good (r : Row n) := r.keys.Nodup ∧ ∀ x, member r x = true ↔ x ∈ r.keys

def insertKey (x : Fin n) (ok : Bool) (r : Row n) : Row n :=
  let check := fetch r.seen x
  let c := r.cost + (height n+1) + check.2 + 1
  if ok && !check.1.isSome then
    let a := write r.seen x ()
    ⟨x :: r.keys, a.1, c+a.2⟩
  else ⟨r.keys, r.seen, c⟩

/-- Reserve one further dictionary read per raw entry for the target
mask. Even an unconditional acceptance test gets this allowance. -/
def pack (ok : Fin n → Bool) : List (Fin n) → Row n
  | [] => empty n
  | x :: xs => insertKey x (ok x) (pack ok xs)

theorem insert_ok (x : Fin n) (ok : Bool) (r : Row n) (hr : Good r) :
    Good (insertKey x ok r) ∧
    ∀ y, y ∈ (insertKey x ok r).keys ↔ (y = x ∧ ok = true) ∨ y ∈ r.keys := by
  obtain ⟨hd,hm⟩ := hr
  unfold insertKey
  dsimp only
  split
  next e =>
    have he : ok = true ∧ member r x = false := by simpa [member] using e
    have hx : x ∉ r.keys := by simpa [← hm x] using he.2
    refine ⟨⟨List.nodup_cons.mpr ⟨hx,hd⟩,?_⟩, fun y => by simp [he.1]⟩
    intro y
    by_cases h : y = x
    · simp [member, h]
    · simpa [member, h] using hm y
  next e =>
    refine ⟨⟨hd,hm⟩,?_⟩
    intro y
    change y ∈ r.keys ↔ _
    refine ⟨Or.inr, ?_⟩
    rintro (⟨rfl,ho⟩|h)
    · apply (hm _).mp
      cases he : (fetch r.seen y).1 <;> simp [ho, member, he] at *
    · exact h

theorem pack_spec (ok : Fin n → Bool) (xs : List (Fin n)) :
    Good (pack ok xs) ∧ ∀ y, y ∈ (pack ok xs).keys ↔ y ∈ xs ∧ ok y = true := by
  induction xs with
  | nil => simp [pack, empty, Good, member]
  | cons x xs ih =>
    obtain ⟨hg,he⟩ := insert_ok x (ok x) _ ih.1
    refine ⟨hg, fun y => ?_⟩
    rw [pack, he, ih.2, List.mem_cons]
    by_cases h : y = x <;> simp [h]

def step (n : ℕ) := 3*(height n+1)+1

theorem pack_cost (ok : Fin n → Bool) (xs : List (Fin n)) :
    (pack ok xs).cost ≤ xs.length * step n := by
  induction xs with
  | nil => simp [pack, empty]
  | cons x xs ih =>
    simp only [pack, insertKey, fetch_cost, List.length_cons, Nat.succ_mul]
    unfold step at *
    split <;> simp only [write_cost] <;> omega

theorem pack_space (ok : Fin n → Bool) (xs : List (Fin n)) :
    (pack ok xs).seen.size + (pack ok xs).keys.length ≤ (pack ok xs).cost := by
  induction xs with
  | nil => simp [pack, empty, Trie.size]
  | cons x xs ih =>
    let r := pack ok xs
    have hh : (write r.seen x ()).1.size ≤ r.seen.size + (write r.seen x ()).2 :=
      Trie.put_size _ _ _ _
    change r.seen.size + r.keys.length ≤ r.cost at ih
    change (insertKey x (ok x) r).seen.size + (insertKey x (ok x) r).keys.length ≤ (insertKey x (ok x) r).cost
    unfold insertKey
    dsimp only
    split <;> simp only [List.length_cons] <;> omega

def mask (ys : List (Fin n)) := pack (fun _ => true) ys

@[simp] theorem mask_mem (ys : List (Fin n)) (x : Fin n) :
    member (mask ys) x = true ↔ x ∈ ys := by
  unfold mask
  rw [(pack_spec _ _).1.2, (pack_spec _ _).2]
  simp

/-- The accumulator is a word of height n + 1 columns. The count
is shared by the dictionary read and the adder, which each use this
many positions per key. -/
def hits (t : Row n) : List (Fin n) → ℕ × ℕ
  | [] => (0,0)
  | x :: xs =>
    let a := hits t xs
    let b := fetch t.seen x
    let c := Bits.adc (height n+1) a.1 0 (if b.1.isSome then 1 else 0)
    (c.1, a.2 + c.2)

theorem hits_spec (t : Row n) (ht : Good t) (xs : List (Fin n)) (hx : xs.Nodup) :
    (hits t xs).1 = (xs.toFinset ∩ t.keys.toFinset).card ∧
    (hits t xs).2 = xs.length * (height n+1) := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hx
    obtain ⟨ha,hb⟩ := ih hd
    have he : (fetch t.seen x).1.isSome = true ↔ x ∈ t.keys := ht.2 x
    have hc : (hits t xs).1 < 2^(height n+1) := by
      rw [ha, pow_succ]
      have hn' := card_le_univ (xs.toFinset ∩ t.keys.toFinset)
      rw [Fintype.card_fin] at hn'
      have hl : n ≤ 2^height n := Nat.le_pow_clog (by decide) _
      have hp : 0 < 2^height n := by positivity
      omega
    have hb' := Bits.adc_spec (height n+1) _ 0
      (if (fetch t.seen x).1.isSome then 1 else 0) hc (by positivity) (by split <;> decide)
    simp only [hits, hb']
    simp only [Nat.add_zero, ha, hb, List.length_cons, Nat.succ_mul, he,
      List.toFinset_cons]
    by_cases h : x ∈ t.keys
    · have e : x ∉ xs.toFinset ∩ t.keys.toFinset := by simp [hn]
      rw [insert_inter_of_mem (by simpa using h), card_insert_of_notMem e]
      simp [h]
    · rw [insert_inter_of_notMem (by simpa using h)]
      simp [h]

end DyadicRank.Route
