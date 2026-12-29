import MathProofs.DyadicRank.StoredHeadBuffer

/-! Exact incremental cost, including the last empty poll unless
fuel was used up. The initial contents of the scratch are immaterial. -/
noncomputable section
namespace DyadicRank.StoredHead
open Arena (Word)
open StoredStream (heads pick)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {I : Type} [LinearOrder I] [Fintype I] {n A B : ℕ} {s : Bank}

theorem buffered_eq (d : Bank) (k : ℕ) (c : I → Option (Word A))
    (hs : shelf A (Fintype.card I) ≤ s.size) (hb : shelf A (Fintype.card I) < 2^B) :
    let a := sweep n d k c
    buffered n B d k s c =
      (a.1,a.2+min k (a.1.length+1)*(Fintype.card I*toll A B)) := by
  induction k generalizing s c with
  | zero => simp [sweep,buffered]
  | succ k ih =>
    obtain ⟨he,hw,hc⟩ := transit_spec c hs hb
    simp only [unfold_buffered,he,hc,unfold_sweep]
    cases e : (pick (heads (peek n d c))).1 with
    | none =>
      have hm : min (k+1) (0+1) = 1 := by omega
      simp only [List.length_nil,hm,Nat.one_mul]
    | some j =>
      have ht := ih (fun i => move j d (c i)) (hs.trans_eq hw.size.symm)
      simp only [ht,List.length_cons,Nat.add_min_add_right,Nat.add_one_mul]
      simp only [Nat.add_assoc]

end DyadicRank.StoredHead
