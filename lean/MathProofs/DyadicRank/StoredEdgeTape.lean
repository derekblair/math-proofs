import MathProofs.DyadicRank.StoredLinkedLayout
import MathProofs.DyadicRank.Barrel
import MathProofs.DyadicRank.Wide

/-! Interleaved edge and order records in the same bank as their
future links. The list in Tape is in *consumption* order. The last
physical pair is consumed first. No list is passed to the reader. -/
noncomputable section
namespace DyadicRank.StoredEdge
open Arena (narrow_ok)
open StoredHit (port)
open StoredTrie (fee stride)
open StoredLinked (firstCell)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window load fetch fetch_probes)
variable {A n w k c p : ℕ} {m d : Bank}

abbrev Item (n : ℕ) := Fin (n+1) × Fin n
abbrev Lists (n : ℕ) := ℕ → List (Fin n)

def prepend (f : Lists n) (a : Item n) : Lists n :=
  fun i => if i = a.1.val then a.2 :: f i else f i

def atPair (A n w k : ℕ) := firstCell A n + k*(w+w)
def atCell (A n k : ℕ) := firstCell A n + k*stride A

theorem before_cell (hw : w ≤ A) (n k : ℕ) : atPair A n w k ≤ atCell A n k :=
  Nat.add_le_add_left (Nat.mul_le_mul_left k (by unfold stride; omega)) _

theorem pair_succ (A n w k : ℕ) : atPair A n w (k+1) = atPair A n w k+w+w := by
  unfold atPair
  rw [Nat.succ_mul]
  omega

theorem cell_succ (A n k : ℕ) : atCell A n (k+1) = atCell A n k+stride A := by
  unfold atCell
  rw [Nat.succ_mul, Nat.add_assoc]

def Tape (A w : ℕ) (m : Bank) : List (Item n) → Prop
  | [] => True
  | a::as =>
    (load w (atPair A n w as.length) m).val = a.1.val ∧
    (load w (atPair A n w as.length+w) m).val = a.2.val ∧ Tape A w m as

theorem Tape.keep {as : List (Item n)} (h : Tape A w m as) (he : Window c p m d)
    (hs : p ≤ firstCell A n ∨ atPair A n w as.length ≤ c) : Tape A w d as := by
  induction as with
  | nil => trivial
  | cons a as ih =>
    rw [List.length_cons,pair_succ] at hs
    have hl : firstCell A n ≤ atPair A n w as.length := Nat.le_add_right _ _
    rw [Tape] at h ⊢
    rw [he.read (w := w) (k := atPair A n w as.length) (by omega),
      he.read (w := w) (k := atPair A n w as.length+w) (by omega)]
    exact ⟨h.1,h.2.1,ih h.2.2 (by omega)⟩

def back (A k w : ℕ) := Barrel.subtractWord A k w

theorem back_eq (h : k+w < 2^A) : ((back A (k+w) w).1.val,(back A (k+w) w).2) = (k,A) := by
  rw [back,Barrel.subtractWord_spec h (Nat.le_add_left _ _),Nat.add_sub_cancel,
    narrow_ok _ _ (by omega : k < 2^A)]

def pull (A w : ℕ) (m : Bank) (k : ℕ) :=
  let z := back A k w
  let t := fetch w z.1.val m
  (t.1.val,z.1.val,z.2+port A t.2)

theorem pull_eq (h : k+w < 2^A) (m : Bank) :
    pull A w m (k+w) = ((load w k m).val,k,fee A w) := by
  obtain ⟨he,hc⟩ := Prod.mk.inj (back_eq h)
  simp only [pull,he,hc,fetch_probes,load,fee,Nat.add_comm A]

end DyadicRank.StoredEdge
