import MathProofs.DyadicRank.StoredBitWalk

/-! A prefix can end in a new leaf, including a literal used only
by later records. Every command can skip unrelated storage. Word zero
is reserved, so it never identifies an operation. -/
namespace DyadicRank.StoredBit.Stream
open StoredUniform
variable {K : Type}

inductive Cmd (K : Type) where
  | leaf (gap : ℕ) (v : K)
  | gate (a : Heap.Op K)

abbrev Code (K : Type) := List (Cmd K)

def start : Cmd K → ℕ → ℕ
  | .leaf gap _, c => c + gap
  | .gate a, c => c + a.gap

def dst : Cmd K → ℕ → ℕ
  | .leaf gap _, c => c + gap
  | .gate a, c => c + a.gap + 4

def cursor : Code K → ℕ
  | [] => 1
  | u :: t => dst u (cursor t) + 2

def top : Code K → ℕ
  | [] => 0
  | .leaf _ _ :: t => top t
  | .gate a :: t => dst (.gate a) (cursor t)

def live : Code K → Finset ℕ
  | [] => ∅
  | u :: t => insert (dst u (cursor t)) (live t)

def leaves : Code K → Finset ℕ
  | [] => ∅
  | .leaf gap _ :: t => insert (cursor t + gap) (leaves t)
  | .gate _ :: t => leaves t

def legal : Code K → Prop
  | [] => True
  | .leaf _ _ :: t => legal t
  | .gate a :: t => legal t ∧ a.x ∈ live t ∧ a.y ∈ live t

theorem start_le (u : Cmd K) (c : ℕ) : c ≤ start u c ∧ start u c ≤ dst u c := by
  cases u <;> simp only [start, dst] <;> omega

theorem cursor_pos (t : Code K) : 0 < cursor t := by
  cases t <;> simp [cursor]

theorem top_lt (t : Code K) : top t < cursor t := by
  induction t with
  | nil => exact Nat.zero_lt_one
  | cons u t ih => cases u <;> simp only [cursor, top, dst] <;> omega

theorem bounds {t : Code K} {i : ℕ} (hi : i ∈ live t) : 0 < i ∧ i + 1 < cursor t := by
  induction t with
  | nil => simp [live] at hi
  | cons u t ih =>
    have hs := start_le u (cursor t)
    have hc := cursor_pos t
    rw [cursor]
    rw [live, Finset.mem_insert] at hi
    rcases hi with h | h
    · omega
    · have := ih h
      omega

theorem old {t : Code K} {i : ℕ} (hi : i ∈ live t) (u : Cmd K) :
    i ≠ dst u (cursor t) := by
  have hb := bounds hi
  have hs := start_le u (cursor t)
  omega

theorem leaves_live {t : Code K} : leaves t ⊆ live t := by
  induction t with
  | nil => exact fun _ h => h
  | cons u t ih =>
    cases u with
    | leaf g z => exact Finset.insert_subset_insert _ ih
    | gate a => exact fun _ h => Finset.mem_insert_of_mem (ih h)

def recOf (a : Heap.Op K) (c : ℕ) : Record K := ⟨dst (.gate a) c, a.x, a.y, a.coeff⟩

def records : Code K → List (Record K)
  | [] => []
  | .leaf _ _ :: t => records t
  | .gate a :: t => recOf a (cursor t) :: records t

variable [CommRing K]

def eval : Cmd K → (ℕ → K) → K
  | .leaf _ z, _ => z
  | .gate a, v => Heap.result a v

def values : Code K → ℕ → K
  | [] => fun _ => 0
  | u :: t => Function.update (values t) (dst u (cursor t)) (eval u (values t))

def diff (i : ℕ) (t : Code K) (d : ℕ → K) : Cmd K → K
  | .leaf gap z => if cursor t + gap = i then z else 0
  | .gate a => differential (values t) d (recOf a (cursor t))

def mark (i : ℕ) : Code K → ℕ → K
  | [] => fun _ => 0
  | u :: t => Function.update (mark i t) (dst u (cursor t)) (diff i t (mark i t) u)

theorem old_value {t : Code K} {j : ℕ} (hj : j ∈ live t) (u : Cmd K) :
    values (u :: t) j = values t j := Function.update_of_ne (old hj u) _ _

theorem old_mark {t : Code K} {j : ℕ} (hj : j ∈ live t) (u : Cmd K) (i : ℕ) :
    mark i (u :: t) j = mark i t j := Function.update_of_ne (old hj u) _ _

end DyadicRank.StoredBit.Stream
