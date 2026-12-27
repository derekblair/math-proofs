import MathProofs.DyadicRank.LinkedCounter

/-! Relocate the occupied prefix into an already initialized block.
Use one address for both ports. The natural count is observational.
A failed borrow stops the copy before any access. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Growth
open Arena (Word narrow narrow_ok)
open Radix.PrimeTape (retreat retreat_zero retreat_succ)
variable {α : Type} {D : ℕ}

def relocate (src : Array α) (i : Word D) (dst : Array α) (m : ℕ) : Array α × ℕ :=
  match h : (retreat i).1 with
  | none => (dst,m)
  | some j =>
    match src[j.val]? with
    | none => (dst,m)
    | some x => relocate src j (dst.setIfInBounds j.val x) (m+1)
termination_by i.val
decreasing_by exact Linked.retreat_lt h

theorem relocate_spec (src : Array α) (k : ℕ) (i : Word D) (dst : Array α) (m : ℕ)
    (hi : i.val = k) (hs : k ≤ src.size) (hd : k ≤ dst.size) :
    let u := relocate src i dst m
    u.1.size = dst.size ∧ u.2 = m+k ∧
      ∀ t, u.1[t]? = if t < k then src[t]? else dst[t]? := by
  induction k generalizing i dst m with
  | zero =>
    rw [relocate]
    split
    · simp
    · rename_i j hj
      rw [retreat_zero _ hi] at hj
      cases hj
  | succ k ih =>
    have hk : k < 2^D := (Nat.lt_succ_self _).trans (hi.symm.trans_lt i.isLt)
    have ha : k < src.size := hs
    have hb : k < dst.size := hd
    have he := retreat_succ i k hi
    rw [relocate]
    split
    · rename_i hj
      rw [he] at hj
      cases hj
    · rename_i j hj
      rw [he] at hj
      rw [← Option.some.inj hj,narrow_ok D k hk,Array.getElem?_eq_getElem ha]
      let b := dst.setIfInBounds k src[k]
      have hsize : b.size = dst.size := by simp [b]
      obtain ⟨hl,hc,hr⟩ := ih (i := narrow D k) (dst := b) (m := m+1)
        (hi := narrow_ok D k hk) (hs := ha.le) (hd := by rw [hsize]; exact hb.le)
      refine ⟨hl.trans hsize,hc.trans (by omega),?_⟩
      intro t
      rw [hr]
      by_cases ht : t = k
      · subst t
        simp [b,Array.getElem?_setIfInBounds,hb,Array.getElem?_eq_getElem ha]
      · have hlt : t < k+1 ↔ t < k := by omega
        have hu : b[t]? = dst[t]? := by
          unfold b
          rw [Array.getElem?_setIfInBounds]
          split_ifs <;> first | rfl | omega
        simp only [hlt,hu]

end DyadicRank.Sieve.Pinned.Discovery.Growth
