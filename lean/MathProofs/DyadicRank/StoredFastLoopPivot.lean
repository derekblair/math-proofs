import MathProofs.DyadicRank.StoredFastLoopMeter

/-! A concrete selector on the key stream. Group the sorted keys by
quotient. The matrix is stored row by row. Retire a pool occurrence
when its identifier is selected, even on inputs outside the field
contract. The guarantees here concern counts and identifier use. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot

def runs (a : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | k :: ks =>
    match runs a ks with
    | [] => [[k]]
    | c :: cs =>
      if k/a = c.headD 0/a then (k :: c) :: cs else [k] :: c :: cs

theorem runs_spec (a : ℕ) (keys : List ℕ) :
    (runs a keys).flatten = keys ∧ (runs a keys).length ≤ keys.length := by
  induction keys with
  | nil => exact ⟨rfl,le_refl _⟩
  | cons k ks ih =>
    rw [runs]
    cases h : runs a ks with
    | nil =>
      rw [h] at ih
      exact ⟨congrArg (List.cons k) ih.1, Nat.succ_le_succ ih.2⟩
    | cons c cs =>
      rw [h] at ih
      by_cases he : k/a = c.headD 0/a <;> simp only [he, ↓reduceIte]
      · exact ⟨congrArg (List.cons k) ih.1, Nat.le.step ih.2⟩
      · exact ⟨congrArg (List.cons k) ih.1, Nat.succ_le_succ ih.2⟩

def columns (a : ℕ) (ks : List ℕ) := runs a (ks.mergeSort (fun x y => x ≤ y))

theorem columns_le (a : ℕ) (ks : List ℕ) : (columns a ks).length ≤ ks.length :=
  (runs_spec a _).2.trans_eq (List.length_mergeSort _)

def power (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | d+1, x, e =>
    let z := power q d (x*x % q) (e/2)
    if e%2 = 0 then z else z*x % q

def cell (m : Array ℕ) (i : ℕ) := m[i]?.getD 0

def identity (a : ℕ) := Array.ofFn fun i : Fin (a*a) =>
  if i.val/a = i.val%a then 1 else 0

def sample (q a : ℕ) (m : Array ℕ) (keys : List ℕ) :=
  Array.ofFn fun x : Fin a =>
    keys.foldl (fun z k => (z + cell m (x.val*a + k%a)) % q) 0

def update (q a : ℕ) (m v : Array ℕ) (i : ℕ) :=
  let inv := power q (Batch.bits q) (cell v i) (q-2)
  let u := Array.ofFn fun y : Fin a => cell m (i*a+y.val) * inv % q
  Array.ofFn fun k : Fin (a*a) =>
    (cell m k.val + q - cell v (k.val/a) * cell u (k.val%a) % q) % q

structure Result where
  kept : List ℕ
  tests : ℕ

def scan (q : ℕ) (pool : List ℕ) : List (List ℕ) → Array ℕ → List ℕ → Result
  | [], _, _ => ⟨[],0⟩
  | c :: cs, m, unused =>
    let a := pool.length
    let v := sample q a m c
    match (List.range a).find? (fun i => cell v i != 0) with
    | none =>
      let z := scan q pool cs m unused
      ⟨z.kept, a + z.tests⟩
    | some i =>
      let x := pool[i]?.getD 0
      if x ∈ unused then
        let z := scan q pool cs (update q a m v i) (unused.erase x)
        ⟨x :: z.kept, i+1 + z.tests⟩
      else
        let z := scan q pool cs m unused
        ⟨z.kept, i+1 + z.tests⟩

theorem scan_spec (q : ℕ) (pool : List ℕ) (cs : List (List ℕ)) (m : Array ℕ)
    (unused : List ℕ) :
    let z := scan q pool cs m unused
    (∃ rest, (z.kept ++ rest).Perm unused) ∧ z.tests ≤ pool.length * cs.length := by
  induction cs generalizing m unused with
  | nil => exact ⟨⟨unused,List.Perm.refl _⟩,Nat.zero_le _⟩
  | cons c cs ih =>
    simp only [scan, List.length_cons, Nat.mul_succ]
    split
    · obtain ⟨he,ht⟩ := ih m unused
      exact ⟨he, (Nat.add_le_add_left ht _).trans_eq (Nat.add_comm ..)⟩
    · rename_i i hi
      have h := List.mem_range.mp (List.mem_of_find?_eq_some hi)
      split
      · rename_i hx
        obtain ⟨⟨rest,he⟩,ht⟩ := ih
          (update q pool.length m (sample q pool.length m c) i) (unused.erase (pool[i]?.getD 0))
        exact ⟨⟨rest,(List.Perm.cons _ he).trans (List.perm_cons_erase hx).symm⟩,
          (Nat.add_le_add h ht).trans_eq (Nat.add_comm ..)⟩
      · obtain ⟨he,ht⟩ := ih m unused
        exact ⟨he,(Nat.add_le_add h ht).trans_eq (Nat.add_comm ..)⟩

end DyadicRank.StoredBit.FastLoop.Pivot
