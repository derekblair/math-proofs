import MathProofs.DyadicRank.StoredTransitRecord
import MathProofs.DyadicRank.StoredSinkPrepare

/-! Read the immutable local image with a bounded cursor. Stop
without pushing the local terminator. Each transition reserves
three global additions, cursor advance and a dispatch, even at
the final stop. The writer pays its own push and label fees. -/
noncomputable section
namespace DyadicRank.StoredTransit
open Arena (Word)
open Batch (bits lt_two_pow)
open Cache.Slots.Deferred (advance advance_spec)
open StoredSource (get get_eq_word Saved unitFee)
open StoredNumber (Reg width perm code encode_eq)
open StoredPad (space)
open StoredOffset (Frame)
open StoredSink (State drain send)
open StoredBuild.Block (move moveGate)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Tape (Code)
variable {m n p u h k t B r : ℕ} {src : Bank}

def rate (B r b w : ℕ) :=
  unitFee B r (StoredSource.width b) + bits r + 3*w + 5

def scan (A n p k B r b : ℕ) (src : Bank) (d : Word (width n p k)) :
    ℕ → Word (bits r) → State t → ℕ → State t × ℕ
  | 0, _, s, c => (s,c)
  | fuel+1, i, s, c =>
    let v := get B 0 r (StoredSource.width b) i src
    let cost := c+(v.2 + bits r + 3*width n p k + 5)
    match convert d v.1 with
    | none => (s,cost)
    | some x =>
      scan A n p k B r b src d fuel (advance (bits r) i.val 1).1 (put A n p k x s) cost

set_option maxHeartbeats 1600000 in
theorem scan_eq (A n : ℕ) (a : Frame k (space m p u h))
    (hb : 0+r*StoredSource.width (width m p u) < 2^B)
    (ps : Code (Reg m p u)) (i : Word (bits r)) (s : State t) (c : ℕ)
    (hr : i.val+ps.length+1 = r) (hs : Saved 0 r src i.val (code (perm m p u) ps)) :
    scan A n p k B r (width m p u) src (origin n p k a.base) (ps.length+1) i s c =
      (drain A (move (dest n a) ps) s,c+(ps.length+1)*rate B r (width m p u) (width n p k)) := by
  induction ps generalizing i s c with
  | nil =>
    rw [List.length_nil] at hr
    have hi : i.val < r := by omega
    change StoredSource.Holds 0 r src i.val (StoredSource.endWord (width m p u)) at hs
    simp only [List.length_nil,Nat.zero_add,Nat.one_mul,scan,get_eq_word hb i hi src,hs hi,
      stop,rate,move,List.map_nil,drain]
  | cons op ps ih =>
    obtain ⟨j,g⟩ := op
    rw [List.length_cons] at hr
    have hi : i.val < r := by omega
    change StoredSource.Holds 0 r src i.val (StoredSource.encode (perm m p u j)
      (StoredNumber.gate (perm m p u) g)) ∧
      Saved 0 r src (i.val+1) (code (perm m p u) ps) at hs
    let z := advance (bits r) i.val 1
    have he : z.1.val = i.val+1 :=
      (advance_spec ((show i.val+1 ≤ r from hi).trans_lt (lt_two_pow r))).2
    let y := send A (dest n a j) (moveGate (dest n a) g) s
    let f := rate B r (width m p u) (width n p k)
    have ht := ih z.1 y (c+f) (by rw [he]; omega) (by rw [he]; exact hs.2)
    rw [List.length_cons,scan]
    simp only [get_eq_word hb i hi src,hs.1 hi,← encode_eq,convert_eq,put_eq]
    refine ht.trans ?_
    exact Prod.ext rfl (show c+f+(ps.length+1)*f = c+(ps.length+1+1)*f by ring)

end DyadicRank.StoredTransit
