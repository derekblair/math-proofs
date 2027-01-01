import MathProofs.DyadicRank.StoredRetainedIndex
import MathProofs.DyadicRank.StoredDual

/-! Each inner coordinate gives one separated pair. The two sides
are read only on their own segments, including when the rank is zero. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Lookup (Packed)
variable {n q w s i x lo y r h : ℕ} {b : Bank} {o : Order (Fin n)} {G : Route.Input n}
  {f : Fin n → ℕ} {xs : List ℕ}

def Block.strip (u : Block) (q : ℕ) (f : Fin n → ℕ) (i lo : ℕ) :
    Hier.Strip (Fin n) (ZMod q) :=
  List.ofFn fun k : Fin u.rank =>
    (fun a => (cell u.coeff ((f a-i)*u.rank+k.val) : ZMod q),
     fun a => (cell u.mask ((f a-lo)*u.rank+k.val) : ZMod q))

theorem strip_length (u : Block) (q : ℕ) (f : Fin n → ℕ) (i lo : ℕ) :
    (u.strip q f i lo).length = u.rank := List.length_ofFn

def task (i x lo y : ℕ) : Job := ⟨i,x,(lo,lo+y)⟩

theorem offset_lt {a d j k : ℕ} (hj : j < a) (hk : k < d) : j*d+k < a*d := by
  have hm := Nat.mul_le_mul_right d hj
  rw [Nat.succ_mul] at hm
  exact (Nat.add_lt_add_left hk _).trans_le hm

variable [Fact q.Prime]

theorem rank_le {N : Rows} {j : Job} (hv : Valid q n w N j xs) (hp : Packed s w b xs)
    (hs : Safe n q h r N j) : (header s w j.size b).rank ≤ r := by
  have ht := merge_rank (q := q) (show j.rows.Nodup from List.nodup_range')
    (Raw.compact_simple N j.rows) hs.edge h
  rw [(hv s b hp).1,← Raw.compact_panel,← ht.2]
  exact hs.peak

theorem product (u : Header) {B : Matrix (Fin u.rank) (Fin n) (ZMod q)}
    (hm : Project.Matches u.keysAt w u.hits b B) (v : Fin x) (z : Fin n)
    (hz : lo ≤ z.val ∧ z.val < lo+y) :
    let t : Block := ⟨u.rank,(collect (sourceAt w b u) (x*u.rank)).1,
      (collect (targetAt w b u lo) (y*u.rank)).1⟩
    ∑ k : Fin u.rank, (cell t.coeff (v.val*u.rank+k.val) : ZMod q) *
      (cell t.mask ((z.val-lo)*u.rank+k.val) : ZMod q) =
      (matrix q x u.rank u.leftAt w b * B) v z := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have ha := offset_lt v.isLt k.isLt
  have hb := offset_lt (show z.val-lo < y by omega) k.isLt
  dsimp only
  rw [get _ ha,get _ hb,targetAt,← Nat.add_assoc,← Nat.add_mul,
    Nat.add_sub_of_le hz.1,hm k z,ZMod.natCast_zmod_val]
  rw [Nat.mul_comm v.val u.rank]
  rfl

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
