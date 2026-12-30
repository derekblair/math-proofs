import MathProofs.DyadicRank.StoredPathSpace

/-! A list cell stores a vertex and the address of the suffix.
Zero terminates the list. Fuel protects the reader on arbitrary banks,
but the cost on a valid image depends on the actual list length. -/
noncomputable section
namespace DyadicRank.StoredPath
open StoredTrie (Cell field fee field_eq)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n A p k x y : ℕ} {s t : Heap} {xs : List (Fin n)}

inductive Chain (A : ℕ) (s : Heap) : List (Fin n) → ℕ → Prop
  | nil : Chain A s [] 0
  | cons {v : Fin n} {vs : List (Fin n)} {p q : ℕ}
      (h : Cell A s.endPos s.mem p v.val q 0) (tail : Chain A s vs q) :
      Chain A s (v::vs) p

theorem Chain.fits (h : Chain A s xs p) : p < 2^A := by
  cases h with
  | nil => exact Nat.two_pow_pos _
  | cons h _ => exact (Nat.le_add_right _ _).trans_lt h.fits

theorem Chain.keep (h : Chain A s xs p) (g : Step A s t k) : Chain A t xs p := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.preserve g.edit g.up) ih

def read (A n : ℕ) (m : Bank) : ℕ → ℕ → List (Fin n) × ℕ
  | 0, _ => ([],0)
  | k+1, p =>
    let z := Bits.zeroTest A p
    if z.1 then ([],z.2+1) else
      let a := field A m p 0 A
      let b := field A m p A A
      let u := read A n m k b.1
      (if h : a.1 < n then ⟨a.1,h⟩::u.1 else [],z.2+1+a.2+b.2+(A+1)+u.2)

def link (A : ℕ) := A+1+fee A A+fee A A+(A+1)

theorem read_cell (h : Cell A s.endPos s.mem p x y 0) (hx : x < n) (k : ℕ) :
    read A n s.mem (k+1) p =
      (⟨x,hx⟩::(read A n s.mem k y).1,link A+(read A n s.mem k y).2) := by
  have ha := h.fits
  unfold StoredTrie.stride at ha
  have hz := Bits.zeroTest_spec A (by omega : p < 2^A)
  simp only [read,hz,decide_eq_true_eq,ite_eq_right (Nat.ne_of_gt h.pos),
    field_eq s.mem (by omega : p+0+A < 2^A),field_eq s.mem (by omega : p+A+A < 2^A),
    Nat.add_zero,h.left,h.right,dite_eq_left hx,link]

theorem read_spec (h : Chain A s xs p) (hk : xs.length < k) :
    read A n s.mem k p = (xs,xs.length*link A+(A+1)) := by
  induction h generalizing k with
  | nil =>
    cases k with
    | zero => simp at hk
    | succ k => simp [read,Bits.zeroTest_spec A (Nat.two_pow_pos A)]
  | cons h _ ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [List.length_cons,Nat.succ_lt_succ_iff] at hk
      rw [read_cell h (Fin.isLt _) k,ih hk]
      simp only [List.length_cons,Nat.succ_mul]
      congr 1
      omega

end DyadicRank.StoredPath
