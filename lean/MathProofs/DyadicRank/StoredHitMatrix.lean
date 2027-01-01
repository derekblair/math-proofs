import MathProofs.DyadicRank.StoredHitRead

/-! Write one column of the current transform, in candidate order,
by successive checked bit addresses in a dirty matrix bank. -/
namespace DyadicRank.StoredHit
open Arena (narrow narrow_ok)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window put put_probes store store_spec)
variable {I : Type} {q A b c : ℕ} {m : Bank}

def cellFee (A b : ℕ) := port A b + A

def putColumn (A b : ℕ) (f : I → ZMod q) : List I → ℕ → Bank → Bank × ℕ
  | [], _, m => (m,0)
  | i::is, c, m =>
    let u := put b c (narrow b (f i).val) m
    let a := Bits.adc A c b 0
    let z := putColumn A b f is a.1 u.1
    (z.1,port A u.2+a.2+z.2)

set_option maxHeartbeats 800000 in
theorem putColumn_spec [DecidableEq I] [NeZero q] (hq : q ≤ 2^b)
    (f : I → ZMod q) (xs : List I) (hm : c+xs.length*b ≤ m.size)
    (hc : c+xs.length*b < 2^A) :
    let z := putColumn A b f xs c m
    Window c (c+xs.length*b) m z.1 ∧ z.2 = xs.length*cellFee A b ∧
      ∀ x ∈ xs, c+xs.idxOf x*b+b ≤ c+xs.length*b ∧
        Cell A b (xs.idxOf x*b) z.1 c (f x) := by
  induction xs generalizing c m with
  | nil =>
    simp only [putColumn,List.length_nil,Nat.zero_mul,Nat.add_zero]
    exact ⟨Window.refl _ _ _,by trivial,by simp⟩
  | cons i is ih =>
    have he : c+(i::is).length*b = c+b+is.length*b := by
      rw [List.length_cons,Nat.succ_mul]
      omega
    rw [he] at hm hc
    obtain ⟨hw,hv⟩ := store_spec (a := m) (k := c) (narrow b (f i).val) (by omega)
    have h := Bits.adc_spec A c b 0 (by omega) (by omega) (by decide)
    obtain ⟨ht,hp,hr⟩ := ih (hm.trans_eq hw.size.symm) hc
    simp only [putColumn,h,Nat.add_zero,he,put_probes]
    refine ⟨(hw.widen le_rfl (Nat.le_add_right _ _)).trans
      (ht.widen (Nat.le_add_right _ _) le_rfl),?_,?_⟩
    · unfold store at hp
      rw [hp,List.length_cons,Nat.succ_mul]
      exact Nat.add_comm (cellFee A b) _
    · intro x hx
      by_cases e : i = x
      · subst x
        simp only [List.idxOf_cons,beq_self_eq_true,ite_true,Nat.zero_mul,Nat.add_zero]
        refine ⟨Nat.le_add_right _ _,?_,by omega,?_⟩
        · exact (show c+b ≤ m.size by omega).trans_eq (ht.size.trans hw.size).symm
        · exact (congrArg Fin.val ((ht.read (Or.inl le_rfl)).trans hv)).trans
            (narrow_ok _ _ ((f i).val_lt.trans_le hq))
      · have hx' := (List.mem_cons.mp hx).resolve_left (Ne.symm e)
        have hi : c+(i::is).idxOf x*b = c+b+is.idxOf x*b := by
          simp only [List.idxOf_cons,beq_iff_eq,ite_eq_right e,Nat.succ_mul]
          omega
        unfold Cell
        rw [hi]
        exact hr x hx'

end DyadicRank.StoredHit
