import MathProofs.DyadicRank.MomentPackedLayout

/-! A visit changes one tag. Its other word access either reads
the successor or writes the new last link. The second result
counts both accesses in bit probes. -/
noncomputable section
namespace DyadicRank.MomentPacked
open Batch (bits)
open MomentLink (Ptr trail)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n k : ℕ} {a : Bank}

def follow (k : ℕ) (b : Ptr n) (j : Fin n) : ℕ → Ptr n → Bank → Bank × ℕ
  | 0, _, a => (a,0)
  | _+1, none, a => (a,0)
  | m+1, some x, a =>
    let u := putTag k x j a
    if m = 0 then (putLink k x b u,2*bits n)
    else
      let z := follow k b j m ((see k n u).link x) u
      (z.1,z.2+2*bits n)

def walked (s : MomentLink.Banks n) (b : Ptr n) (j : Fin n) (m : ℕ) (p : Ptr n) :=
  let t := trail s.link b j m p s.tag
  ({s with link := t.1, tag := t.2.1}, t.2.2)

theorem follow_spec (b : Ptr n) (j : Fin n) (m : ℕ) (p : Ptr n) (ha : stop k n ≤ a.size) :
    Window k (stop k n) a (follow k b j m p a).1 ∧
    see k n (follow k b j m p a).1 = (walked (see k n a) b j m p).1 ∧
    (follow k b j m p a).2 = (walked (see k n a) b j m p).2 * (2*bits n) := by
  induction m generalizing p a with
  | zero => exact ⟨Window.refl _ _ _,rfl,(Nat.zero_mul _).symm⟩
  | succ m ih =>
    cases p with
    | none => exact ⟨Window.refl _ _ _,rfl,(Nat.zero_mul _).symm⟩
    | some x =>
      obtain ⟨e,r⟩ := putTag_spec x j ha
      by_cases h : m = 0
      · obtain ⟨u,v⟩ := putLink_spec x b (ha.trans_eq e.size.symm)
        simp only [follow,ite_eq_left h]
        refine ⟨e.trans u,?_,?_⟩
        · rw [v,r]
          simp only [walked,trail,ite_eq_left h]
        · simp only [walked,trail,ite_eq_left h,Nat.one_mul]
      · obtain ⟨u,v,c⟩ := ih ((see k n (putTag k x j a)).link x) (ha.trans_eq e.size.symm)
        simp only [follow,ite_eq_right h]
        refine ⟨e.trans u,?_,?_⟩
        · rw [v,r]
          simp only [walked,trail,ite_eq_right h]
        · rw [c,r]
          simp only [walked,trail,ite_eq_right h,Nat.succ_mul]

end DyadicRank.MomentPacked
