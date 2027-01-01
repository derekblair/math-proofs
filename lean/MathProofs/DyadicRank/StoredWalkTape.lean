import MathProofs.DyadicRank.StoredWalkIngest
import MathProofs.DyadicRank.SlabBits

/-! Valid-input semantics for interleaved pairs. The cursor advances by
two fields for either kind of record. Only the specification has a list
of pairs. The implementation retains reversed occurrence lists. -/
noncomputable section
namespace DyadicRank.StoredWalk.File
open Sieve.Pinned.Discovery.Bitmap
open Slab (Bank)
variable {n : ℕ} (u : Bank) (w : ℕ)

def tape : ℕ → List (Item n) → Prop
  | _, [] => True
  | j, a :: xs =>
    (Slab.load w j u).val = a.1.val ∧ (Slab.load w (j+w) u).val = a.2.val ∧
      tape (j+w+w) xs

def collect : ℕ → ℕ → Heads n → Heads n × ℕ
  | 0, _, v => (v,0)
  | k+1, j, v =>
    let x := Slab.fetch w j u
    let y := Slab.fetch w (j+w) u
    let t := collect k (j+w+w) (put v x.1.val y.1.val)
    (t.1, x.2 + y.2 + t.2)

theorem collect_spec (xs : List (Item n)) (j : ℕ) (v : Heads n) (h : tape u w j xs) :
    let t := collect u w xs.length j v
    t.2 = xs.length * (w+w) ∧ ∀ x : Fin n,
      t.1[x.val] = (select x.val xs).reverse ++ v[x.val] := by
  induction xs generalizing v j with
  | nil => simp [collect, select]
  | cons a xs ih =>
    rw [tape] at h
    obtain ⟨hp,hr⟩ := ih (j+w+w) (put v a.1.val a.2.val) h.2.2
    unfold Slab.load at h
    simp only [List.length_cons, collect, Slab.fetch_probes, h.1, h.2.1, hp, hr, put_read]
    constructor
    · rw [Nat.succ_mul, Nat.add_comm]
    intro x
    by_cases he : a.1.val = x.val <;> simp [select, he]

theorem rows_spec (xs : List (Item n)) (j : ℕ) (N : Graph n)
    (ht : tape u w j xs) (hN : ∀ x : Fin n, select x.val xs = N x) :
    squeeze (collect u w xs.length j (empty n)).1 = Stamp.compact N := by
  apply squeeze_eq
  intro x
  rw [(collect_spec u w xs j (empty n) ht).2, hN]
  simp [empty]

end DyadicRank.StoredWalk.File
