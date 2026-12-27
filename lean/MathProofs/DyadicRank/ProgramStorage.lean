import MathProofs.DyadicRank.ProgramSizing
import MathProofs.DyadicRank.TapeProgram

/-! Allocate a logical array of exactly the measured size, including
the possible zero-size case. Each push has a checked cursor address. -/
noncomputable section
namespace DyadicRank.Tape.Ram
open Arena Cache.Slots.Deferred
variable {I : Type} [Fintype I] {b L : ℕ}

def initRate (b a L : ℕ) := framePort b a L + L + L + 1

def provision (d : Word L) : ℕ → Word L → Store I b → Store I b × ℕ
  | 0, _, m => (m,0)
  | fuel+1, i, m =>
    let c := before i d
    if c.1 then
      let j := advance L i.val 1
      let u := provision d fuel j.1 (m.push (halt I b))
      (u.1,u.2+(framePort b (addrBits I) L + c.2 + j.2 + 1))
    else (m,c.2+1)

theorem provision_spec (d : Word L) (fuel : ℕ) (i : Word L) (m : Store I b)
    (hm : m.size = i.val) (hi : i.val ≤ d.val) (hf : d.val-i.val < fuel) :
    let u := provision d fuel i m
    u.1.size = d.val ∧ u.2 = (d.val-i.val)*initRate b (addrBits I) L + (L+1) := by
  induction fuel generalizing i m with
  | zero => omega
  | succ fuel ih =>
    simp only [provision,before_spec,decide_eq_true_eq]
    by_cases h : i.val < d.val
    · have ht : i.val+1 < 2^L := by have := d.isLt; omega
      have ha := advance_spec (L := L) (x := i.val) (y := 1) ht
      have hj : (narrow L (i.val+1)).val = i.val+1 := narrow_ok _ _ ht
      obtain ⟨hu,hc⟩ := ih (narrow L (i.val+1)) (m.push (halt I b))
        (by rw [hj,Array.size_push,hm]) (by rw [hj]; omega) (by rw [hj]; omega)
      rw [hj] at hc
      rw [if_pos h,ha.1]
      refine ⟨hu,?_⟩
      have he : d.val-i.val = d.val-(i.val+1)+1 := by omega
      rw [he,Nat.succ_mul (d.val-(i.val+1)) (initRate b (addrBits I) L)]
      exact (congrArg (· + initRate b (addrBits I) L) hc).trans (Nat.add_right_comm _ _ _)
    · rw [if_neg h]
      have he : i.val = d.val := by omega
      exact ⟨hm.trans he,by simp [he]⟩

def newStore (I : Type) [Fintype I] (b : ℕ) (d : Word L) : Store I b × ℕ :=
  provision d (d.val+1) (narrow L 0) (Array.emptyWithCapacity d.val)

theorem newStore_spec (I : Type) [Fintype I] (b : ℕ) (d : Word L) :
    (newStore I b d).1.size = d.val ∧
      (newStore I b d).2 = d.val*initRate b (addrBits I) L + (L+1) := by
  have hz : (narrow L 0).val = 0 := narrow_ok _ _ (by positivity)
  simpa only [newStore,hz,Nat.sub_zero] using
    provision_spec d (d.val+1) (narrow L 0) (Array.emptyWithCapacity d.val : Store I b)
      (by rw [hz]; rfl) (by rw [hz]; exact Nat.zero_le _) (by omega)

end DyadicRank.Tape.Ram
