import MathProofs.DyadicRank.MomentStreamRow
import MathProofs.DyadicRank.MomentStreamFlags
import MathProofs.DyadicRank.NeighborCursor

/-! A single cursor and one stamp bank cross every row boundary.
The words, raw lengths and hit lists in the invariant are logical. -/
noncomputable section
namespace DyadicRank.MomentStream
open Arena (Word)
open Batch (bits)
open MomentSep.Marks (hits)
open Route (Input)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n A k e : ℕ} {b : Bank}

structure State (n A : ℕ) where
  pos : Option (Word A)
  stamps : Bank
  table : Index n
  cost : ℕ

def visit (b : Bank) (e : ℕ) (t : State n A) (x : Fin n) : State n A :=
  let v := row x b (e+1) t.pos t.stamps 0
  if v.hit then ⟨v.pos,v.stamps,add t.table x,t.cost+v.cost+(bits n+2)⟩
  else ⟨v.pos,v.stamps,t.table,t.cost+v.cost⟩

def stream (N : Input n) : List (Fin n) → List (Option (Fin n))
  | [] => []
  | x :: xs => line (N x) (stream N xs)

def raw (N : Input n) (xs : List (Fin n)) := (xs.map fun x => (N x).length).sum

def bill (A h m l j : ℕ) := l*(inputCost A h+touchCost A h)+m*(inputCost A h+2*h)+j*(h+2)

def Done (t : State n A) (k : ℕ) (seen : List (Fin n)) (c : ℕ) :=
  t.pos = addr A k ∧ Valid t.table seen ∧ t.cost = c

theorem finish_step (N : Input n) (x : Fin n) (xs seen : List (Fin n)) (t : State n A)
    (ha : n*bits n < 2^A) (hf : Fresh t.stamps (x :: xs)) (hx : x ∉ xs)
    (hp : t.pos = addr A k) (hv : Valid t.table seen)
    (hr : Reads A b k (stream N (x :: xs))) (hl : (N x).length ≤ e) :
    let u := visit b e t x
    let l := (N x).length
    let j := hits N [x]
    Fresh u.stamps xs ∧ Reads A b (k+(l+1)*bits n) (stream N xs) ∧
      Done u (k+(l+1)*bits n) (seen ++ j) (t.cost+rowCost A (bits n) l+j.length*(bits n+2)) := by
  obtain ⟨ht,hs⟩ := begin_row hf
  rw [stream] at hr
  obtain ⟨a',hf',hr',hw⟩ := row_spec ha ht hx hs _ _ hr (Nat.lt_succ_of_le hl)
  simp only [Finset.card_empty,Finset.empty_union] at hw
  by_cases he : (N x).toFinset.card = n-1
  · simp [visit,hp,hw,Done,hits,MomentDensity.degree,he,hf',hr',add_valid hv x]
  · simp [visit,hp,hw,Done,hits,MomentDensity.degree,he,hf',hr',hv]

end DyadicRank.MomentStream
