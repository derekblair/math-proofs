import MathProofs.DyadicRank.StoredHitMatrix
import MathProofs.DyadicRank.StoredHitColumn

/-! Column-major placement from the logical transform. Both cursors
cross every word including the last word of the last column. -/
namespace DyadicRank.StoredHit
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I : Type} {q A b c : ℕ} {m : Bank}

def lay (A b : ℕ) (P : Matrix I I (ZMod q)) (xs : List I) :
    List I → ℕ → Bank → Bank × ℕ
  | [], _, m => (m,0)
  | i::is, c, m =>
    let u := putColumn A b (fun x => P x i) xs c m
    let a := Bits.adc A c (xs.length*b) 0
    let z := lay A b P xs is a.1 u.1
    (z.1,u.2+a.2+z.2)

set_option maxHeartbeats 1000000 in
theorem lay_spec [DecidableEq I] [NeZero q] (hq : q ≤ 2^b)
    (P : Matrix I I (ZMod q)) (xs is : List I)
    (hm : c+is.length*(xs.length*b) ≤ m.size)
    (hc : c+is.length*(xs.length*b) < 2^A) :
    let z := lay A b P xs is c m
    Window c (c+is.length*(xs.length*b)) m z.1 ∧
      z.2 = is.length*(xs.length*cellFee A b+A) ∧
      ∀ x ∈ xs, Image A b (xs.length*b) (xs.idxOf x*b) z.1 (P x) c is := by
  induction is generalizing c m with
  | nil =>
    simp only [lay,List.length_nil,Nat.zero_mul,Nat.add_zero]
    exact ⟨Window.refl _ _ _,by trivial,fun _ _ => trivial⟩
  | cons i is ih =>
    have he : c+(i::is).length*(xs.length*b) =
        c+xs.length*b+is.length*(xs.length*b) := by
      rw [List.length_cons,Nat.succ_mul]
      omega
    rw [he] at hm hc
    have ha := Bits.adc_spec A c (xs.length*b) 0 (by omega) (by omega) (by decide)
    obtain ⟨hw,hp,hr⟩ := putColumn_spec (A := A) (c := c) (m := m)
      hq (fun x => P x i) xs (by omega) (by omega)
    obtain ⟨ht,hf,hi⟩ := ih (hm.trans_eq hw.size.symm) hc
    simp only [lay,ha,Nat.add_zero,he]
    refine ⟨(hw.widen le_rfl (Nat.le_add_right _ _)).trans
      (ht.widen (Nat.le_add_right _ _) le_rfl),?_,?_⟩
    · rw [hp,hf,List.length_cons,Nat.succ_mul,Nat.add_comm]
    · intro x hx
      obtain ⟨hl,hs,hb,hv⟩ := hr x hx
      exact ⟨⟨hs.trans_eq ht.size.symm,hb,(congrArg Fin.val
        (ht.read (Or.inl hl))).trans hv⟩,hi x hx⟩

end DyadicRank.StoredHit
