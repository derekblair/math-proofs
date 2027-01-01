import MathProofs.DyadicRank.StoredLabelCall
import MathProofs.DyadicRank.StoredDoubleCopy

/-! A snapshot is only a specification of the words in a region.
The implementation below copies the words with a one-sided merge.
Both binary search and rectangular readback survive relocation. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank fetch)
open Lookup (Packed)

def words (p w m : ℕ) (b : Bank) :=
  (List.range m).map fun i => (fetch w (p+w*i) b).1.val

variable {p s w m : ℕ} {b c : Bank}

theorem length (p w m : ℕ) (b : Bank) : (words p w m b).length = m := by
  rw [words,List.length_map,List.length_range]

theorem packed (p w m : ℕ) (b : Bank) : Packed p w b (words p w m b) := by
  intro i hi
  simp [words]

theorem read (hp : Packed s w c (words p w m b)) {i : ℕ} (hi : i < m) :
    (fetch w (s+w*i) c).1.val = (fetch w (p+w*i) b).1.val := by
  exact (hp i (by rwa [length])).trans (by simp [words])

theorem search (hp : Packed s w c (words p w m b)) (k fuel lo hi : ℕ) (hh : hi ≤ m) :
    Lookup.search s w k c fuel lo hi = Lookup.search p w k b fuel lo hi := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ fuel ih =>
    by_cases h : lo < hi
    · have hm : lo+(hi-lo)/2 < hi := by omega
      simp only [Lookup.search,ite_eq_left h,read hp (hm.trans_le hh),
        Sieve.Pinned.Discovery.Bitmap.Slab.fetch_probes]
      rw [ih (lo+(hi-lo)/2+1) hi hh,ih lo (lo+(hi-lo)/2) (hm.le.trans hh)]
    · simp only [Lookup.search,ite_eq_right h]

theorem matches_copy {q n d : ℕ} {B : Matrix (Fin d) (Fin n) (ZMod q)}
    (hp : Packed s w c (words p w m b)) (hb : Project.Matches p w m b B) :
    Project.Matches s w m c B := by
  intro i j
  exact (congrArg Prod.fst (search hp (j.val*d+i.val) (Nat.log2 m+1) 0 m le_rfl)).trans (hb i j)

def matrix (q x d s w : ℕ) (c : Bank) : Matrix (Fin x) (Fin d) (ZMod q) :=
  Matrix.of fun i j => ((fetch w (s+w*(d*i.val+j.val)) c).1.val : ZMod q)

theorem matrix_copy {x : ℕ} {l : Frame}
    (hp : Packed s l.w c (words (limit l) l.w (l.a*x) b)) (q : ℕ) :
    matrix q x l.a s l.w c = Project.decode q x l b := by
  ext i j
  have hi := Nat.mul_le_mul_left l.a i.isLt
  rw [Nat.mul_succ] at hi
  have he : l.a*i.val+j.val < l.a*x := by omega
  simp only [matrix,Project.decode,Matrix.of_apply,read hp he]
  simp only [Project.pos,Project.line,
    Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
