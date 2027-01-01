import MathProofs.DyadicRank.StoredPathChain
import MathProofs.DyadicRank.StoredHeadWrite
import MathProofs.DyadicRank.MomentStreamRow

/-! Follow a raw list directly into the output cursor. Each visited
cell emits one vertex before the next pointer is followed. The null
pointer emits a stop, even for an empty row. -/
noncomputable section
namespace DyadicRank.StoredLinked
open Arena (Word)
open MomentStream (line)
open StoredPath (Heap Chain link)
open StoredTrie (Cell field field_eq)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n A B p q k : ℕ} {s : Heap} {xs : List (Fin n)}

abbrev Sink (B : ℕ) := Bank × Option (Word B) × ℕ

def feed (us : List (Option (Fin n))) (t : ℕ) (d : Sink B) : Sink B :=
  let z := StoredHead.write us d.2.1 d.1
  (z.1,z.2.1,d.2.2+z.2.2+t)

theorem feed_cons (u : Option (Fin n)) (us : List (Option (Fin n))) (t r : ℕ) (d : Sink B) :
    feed us r (feed [u] t d) = feed (u::us) (t+r) d := by
  simp only [feed,StoredHead.write,Nat.add_zero]
  exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))

theorem feed_append (us vs : List (Option (Fin n))) (t r : ℕ) (d : Sink B) :
    feed vs r (feed us t d) = feed (us++vs) (t+r) d := by
  induction us generalizing d with
  | nil =>
    simp only [List.nil_append,feed,StoredHead.write,Nat.add_zero]
    exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
  | cons u us ih =>
    have he : feed (u::us) t d = feed us t (feed [u] 0 d) := by rw [feed_cons,Nat.zero_add]
    rw [he,ih,feed_cons,Nat.zero_add,List.cons_append]

def walk (A n : ℕ) (m : Bank) : ℕ → ℕ → Sink B → Sink B
  | 0, _, d => d
  | k+1, p, d =>
    let z := Bits.zeroTest A p
    if z.1 then feed [(none : Option (Fin n))] (z.2+1) d else
      let a := field A m p 0 A
      let b := field A m p A A
      if h : a.1 < n then
        let v : Fin n := ⟨a.1,h⟩
        walk A n m k b.1 (feed [some v] (z.2+1+a.2+b.2+(A+1)) d)
      else d

theorem walk_cell (v : Fin n) (h : Cell A s.endPos s.mem p v.val q 0) (k : ℕ) (d : Sink B) :
    walk A n s.mem (k+1) p d = walk A n s.mem k q (feed [some v] (link A) d) := by
  have ha := h.fits
  unfold StoredTrie.stride at ha
  have hz := Bits.zeroTest_spec A (by omega : p < 2^A)
  simp only [walk,hz,decide_eq_true_eq,ite_eq_right (Nat.ne_of_gt h.pos),
    field_eq s.mem (by omega : p+0+A < 2^A),field_eq s.mem (by omega : p+A+A < 2^A),
    Nat.add_zero,h.left,h.right,dite_eq_left v.isLt,link]

theorem walk_eq (h : Chain A s xs p) (hk : xs.length < k) (d : Sink B) :
    walk A n s.mem k p d = feed (line xs []) (xs.length*link A+(A+1)) d := by
  induction h generalizing k d with
  | nil =>
    cases k with
    | zero => simp at hk
    | succ k => simp [walk,Bits.zeroTest_spec A (Nat.two_pow_pos A),line]
  | @cons v vs p q h _ ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [List.length_cons,Nat.succ_lt_succ_iff] at hk
      have he : link A+(vs.length*link A+(A+1)) = vs.length*link A+link A+(A+1) := by omega
      simp only [walk_cell v h,ih hk,feed_cons,List.length_cons,Nat.succ_mul,he,
        line,List.map_cons,List.cons_append]

end DyadicRank.StoredLinked
