import MathProofs.DyadicRank.StoredReserveInstall
import MathProofs.DyadicRank.FlatSlice
import MathProofs.DyadicRank.StoredHitEmit

/-! Select a recorded base by counting down the bank number. For
the eight-bank layout the scan can be unrolled in eight registers.
Read or replace an in-range word in the absolute address space. -/
noncomputable section
namespace DyadicRank.StoredReserve
open Arena (Word narrow narrow_ok)
open Batch (bits lt_two_pow)
open StoredOrder (counter retreat_eq)
open Radix.PrimeTape (retreat)
open MomentPacked.Cursor (index index_eq)
open StoredArena (start end_bound)
open StoredHit (port)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr addAddr addAddr_eq)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank fetch put load store fetch_probes put_probes)
variable {A k i h j w : ℕ} {ws : List ℕ}

def select : List (Span A) → Word h → Option (Word A) × ℕ
  | [], _ => (none,1)
  | p::ps, x =>
    let r := retreat x
    match r.1 with
    | none => (p.1,r.2+2+(A+1))
    | some y =>
      let z := select ps y
      (z.1,r.2+2+z.2)

theorem select_eq (A k : ℕ) (hi : i < ws.length) (hh : i < 2^h) :
    select (plan A ws (addr A k)).spans (narrow h i) =
      (addr A (start k ws i),(i+1)*(h+2)+(A+1)) := by
  induction ws generalizing k i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero =>
      simp [plan,select,retreat_eq,narrow_ok _ _ hh,counter,start]
    | succ i =>
      have hj : i < ws.length := by simpa using hi
      have hg : i < 2^h := by omega
      simp only [plan,addAddr_eq,select,retreat_eq,narrow_ok _ _ hh,counter,ih (k+w) hj hg]
      refine Prod.ext ?_ ?_
      · simp only [start,List.take_succ_cons,List.sum_cons,Nat.add_assoc]
      · dsimp only
        rw [Nat.succ_mul (i+1)]
        omega

def locate {m : ℕ} (ps : List (Span A)) (i : Fin m) (j : ℕ) :=
  let s := select ps (narrow (bits m) i.val)
  let t := addAddr s.1 (addr A j)
  (index t.1,s.2+t.2)

def seekFee (A m i : ℕ) := (i+1)*(bits m+2)+(A+1)+A

theorem locate_eq (ha : k+ws.sum < 2^A) (i : Fin ws.length) (hj : j ≤ ws[i.val]) :
    locate (plan A ws (addr A k)).spans i j =
      (start k ws i.val+j,seekFee A ws.length i.val) := by
  have he := (Nat.add_le_add_left hj _).trans (end_bound k i.isLt)
  simp only [locate,select_eq A k i.isLt (i.isLt.trans (lt_two_pow _)),addAddr_eq,
    index_eq (he.trans_lt ha),seekFee]

def readAt {m : ℕ} (ps : List (Span A)) (i : Fin m) (j w : ℕ) (d : Bank) :=
  let p := locate ps i j
  let t := fetch w p.1 d
  (t.1,p.2+port A t.2)

def writeAt {m : ℕ} (ps : List (Span A)) (i : Fin m) (j : ℕ) (x : Word w) (d : Bank) :=
  let p := locate ps i j
  let t := put w p.1 x d
  (t.1,p.2+port A t.2)

def accessFee (A m i w : ℕ) := seekFee A m i + port A w

theorem readAt_eq (ha : k+ws.sum < 2^A) (i : Fin ws.length) (hj : j+w ≤ ws[i.val]) (d : Bank) :
    readAt (plan A ws (addr A k)).spans i j w d =
      (load w (start k ws i.val+j) d,accessFee A ws.length i.val w) := by
  simp only [readAt,locate_eq ha i ((Nat.le_add_right j w).trans hj),fetch_probes,accessFee,load]

theorem writeAt_eq (ha : k+ws.sum < 2^A) (i : Fin ws.length) (hj : j+w ≤ ws[i.val])
    (x : Word w) (d : Bank) :
    writeAt (plan A ws (addr A k)).spans i j x d =
      (store (start k ws i.val+j) x d,accessFee A ws.length i.val w) := by
  simp only [writeAt,locate_eq ha i ((Nat.le_add_right j w).trans hj),put_probes,accessFee,store]

end DyadicRank.StoredReserve
