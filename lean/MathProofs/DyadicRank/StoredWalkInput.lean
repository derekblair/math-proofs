import MathProofs.DyadicRank.StoredWalkTape
import MathProofs.DyadicRank.StoredWalkSurvey
import MathProofs.DyadicRank.StoredWalkPins

/-! A valid file supplies immutable signed weights and interleaved
order and edge fields. Infer the number of pairs from the bit length.
No correctness claim is made here for malformed files. -/
noncomputable section
namespace DyadicRank.StoredWalk.File
open Sieve.Pinned.Discovery.Bitmap
open Slab (Bank)
open Batch (bits)
variable {p n : ℕ}

def front (p n M : ℕ) := (p+2)*n*(bits M+1)
def stride (n : ℕ) := max 1 (bits n + bits n)
def pairs (p n M : ℕ) (u : Bank) := (u.size - front p n M) / stride n
def shape (p n M : ℕ) (u : Bank) : StoredBit.Shape := ⟨n,pairs p n M u - n,M,p⟩

def encode (v : ℤ) := 2*v.natAbs + if v < 0 then 1 else 0
def signed (k : ℕ) : ℤ := if k % 2 = 0 then (k/2 : ℕ) else -((k/2 : ℕ) : ℤ)

theorem signed_encode (v : ℤ) : signed (encode v) = v := by
  unfold signed encode
  split <;> split <;> omega

def field (M : ℕ) (u : Bank) (j : StoredBit.Pattern.Role p × Fin n) :=
  Slab.load (bits M+1) ((finProdFinEquiv (slot j)).val * (bits M+1)) u

def weight (M : ℕ) (u : Bank) (j : StoredBit.Pattern.Role p × Fin n) :=
  signed (field M u j).val

def rows (p n M : ℕ) (u : Bank) :=
  squeeze (collect u (bits n) (pairs p n M u) (front p n M) (empty n)).1

structure Valid (M : ℕ) (u : Bank) (N : Graph n) (z : StoredBit.Pattern.Weight p n) : Prop where
  size : u.size = front p n M + (raw N+n)*stride n
  bound : ∀ j, (z j).natAbs ≤ M
  weights : ∀ j, (field M u j).val = encode (z j)
  payload : ∃ xs : List (Item n), xs.length = raw N+n ∧
    tape u (bits n) (front p n M) xs ∧ (∀ a ∈ xs, a.1.val ≠ a.2.val) ∧
    (∀ x : Fin n, select x.val xs = N x) ∧ (select n xs).Perm (List.finRange n)

variable {M : ℕ} {u : Bank} {N : Graph n} {z : StoredBit.Pattern.Weight p n}

theorem Valid.count (h : Valid M u N z) : pairs p n M u = raw N+n := by
  rw [pairs, h.size, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (by unfold stride; omega)]

theorem Valid.read (h : Valid M u N z) :
    rows p n M u = Stamp.compact N ∧ (weight M u : StoredBit.Pattern.Weight p n) = z ∧
      (∀ x, x ∉ N x) ∧
      (collect u (bits n) (pairs p n M u) (front p n M) (empty n)).2 =
        (raw N+n)*(bits n+bits n) := by
  obtain ⟨xs,hl,ht,hd,hr,_⟩ := h.payload
  rw [rows, h.count, ← hl]
  refine ⟨rows_spec u _ _ _ N ht hr, ?_, ?_, (collect_spec u _ _ _ _ ht).1⟩
  · funext j
    rw [weight, h.weights, signed_encode]
  · intro x
    rw [← hr x]
    exact no_self xs hd x

end DyadicRank.StoredWalk.File
