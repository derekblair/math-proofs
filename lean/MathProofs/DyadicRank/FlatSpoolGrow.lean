import MathProofs.DyadicRank.FlatSpoolHead

/-! Walk to the proposed end and back, turning each encountered
blank into zero. The machine has no length query or append operation. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word narrow)
open Slab (Bank)

def provisionTo : ℕ → Strip → Strip × ℕ
  | 0, s => (s,0)
  | k+1, [] =>
    let t := provisionTo k []
    (narrow 1 0 :: t.1,t.2+4)
  | k+1, x::s =>
    let t := provisionTo k s
    (x :: t.1,t.2+3)

theorem provision_list (k : ℕ) (s : Strip) :
    provisionTo k s =
      (s ++ List.replicate (k-s.length) (narrow 1 0),3*k+(k-s.length)) := by
  induction k generalizing s with
  | zero => simp [provisionTo]
  | succ k ih =>
    cases s with
    | nil =>
      simp only [provisionTo,ih,List.length_nil,Nat.sub_zero,List.nil_append,
        List.replicate_succ]
      exact Prod.ext rfl (by dsimp only; omega)
    | cons x s =>
      simp only [provisionTo,ih,List.length_cons,Nat.succ_sub_succ_eq_sub,List.cons_append]
      exact Prod.ext rfl (by dsimp only; omega)

theorem pad_list (b : Bank) (k : ℕ) :
    (Elastic.pad b k).toList = b.toList ++ List.replicate k (narrow 1 0) := by
  induction k with
  | zero => simp [Elastic.pad]
  | succ k ih => simp [Elastic.pad,ih,List.replicate_succ',List.append_assoc]

theorem provision_eq (k : ℕ) (b : Bank) :
    provisionTo k b.toList = ((extend k b).toList,3*k+(k-b.size)) := by
  rw [provision_list,Array.length_toList,extend,pad_list]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
