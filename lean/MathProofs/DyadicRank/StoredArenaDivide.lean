import MathProofs.DyadicRank.StoredArenaLayout

/-! The next bank starts at the exclusive end obtained by adding
the number of bits delivered to the current base. A final addition
returns the unused suffix pointer even at exact capacity. -/
noncomputable section
namespace DyadicRank.StoredArena
open Arena (Word)
open Batch (bits lt_two_pow)
open MomentPacked.Cursor (index index_eq)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr addAddr addAddr_eq)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {A k : ℕ} {ws : List ℕ} {d : Bank}

structure Parts (A : ℕ) where
  banks : List Bank
  next : Option (Word A)
  cost : ℕ

def divide (d : Bank) : List ℕ → Option (Word A) → Parts A
  | [], c => ⟨[],c,0⟩
  | w::ws, c =>
    let t := copy d c w
    let p := addAddr c t.pos
    let z := divide d ws p.1
    ⟨t.bank::z.banks,z.next,t.cost+(p.2+1)+z.cost⟩

def fee (A : ℕ) (ws : List ℕ) := ws.sum*bitFee A + ws.length*(A+1)

theorem divide_eq (hd : k+ws.sum ≤ d.size) (ha : k+ws.sum < 2^A) :
    divide d ws (addr A k) = ⟨chunks d k ws,addr A (k+ws.sum),fee A ws⟩ := by
  induction ws generalizing k with
  | nil => simp [divide,chunks,fee]
  | cons w ws ih =>
    rw [List.sum_cons] at hd ha
    simp only [divide,copy_eq (by omega : k+w ≤ d.size) (by omega : k+w < 2^A),addAddr_eq,
      ih (k := k+w) (by omega) (by omega),chunks,List.sum_cons,Nat.add_assoc]
    congr 1
    rw [fee,fee,List.length_cons,List.sum_cons,Nat.add_mul,Nat.succ_mul]
    omega

def allocate (ws : List ℕ) (d : Bank) := divide d ws (addr (bits ws.sum) 0)

theorem allocate_eq (h : ws.sum ≤ d.size) :
    allocate ws d = ⟨chunks d 0 ws,addr (bits ws.sum) ws.sum,fee (bits ws.sum) ws⟩ := by
  simpa only [Nat.zero_add,allocate] using divide_eq (k := 0) (ws := ws)
    (by simpa using h : 0+ws.sum ≤ d.size) (by simpa using lt_two_pow ws.sum :
      0+ws.sum < 2^bits ws.sum)

theorem allocate_spec (h : ws.sum ≤ d.size) :
    let z := allocate ws d
    z.banks.map Array.size = ws ∧ index z.next = ws.sum ∧
      join z.banks ++ d.extract (index z.next) d.size = d ∧
      (d.extract (index z.next) d.size).size = d.size-ws.sum ∧
      z.cost = fee (bits ws.sum) ws := by
  dsimp only
  rw [allocate_eq h]
  simp only [index_eq (lt_two_pow ws.sum)]
  exact ⟨chunk_sizes (by simpa using h),trivial,join_suffix h,Array.size_extract_of_le le_rfl,
    trivial⟩

end DyadicRank.StoredArena
