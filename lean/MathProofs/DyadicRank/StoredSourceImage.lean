import MathProofs.DyadicRank.StoredSourcePush

/-! The suffix cannot destroy the newly saved word. Thus the
whole source survives, including the stop for an empty program. -/
noncomputable section
namespace DyadicRank.StoredSource
open Arena (Word)
open Batch (bits)
open Tape (Code)
open Tape.Ram (addrBits)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I : Type} [Fintype I] {A k n : ℕ} {d : Bank}

theorem save_spec (ha : k+n*width (addrBits I) < 2^A)
    (hd : k+n*width (addrBits I) ≤ d.size) (ps : Code I) (i : Word (bits n))
    (hn : i.val+ps.length+1 = n) :
    let w := width (addrBits I)
    let u := save A k n ps i d
    Window k (k+n*w) d u.1 ∧ Earlier k n w i.val d u.1 ∧ Saved k n u.1 i.val ps ∧
      u.2 = (ps.length+1)*writeFee A n w := by
  induction ps generalizing i d with
  | nil =>
    rw [List.length_nil] at hn
    obtain ⟨hw,hv,hx,_,hc⟩ := push_spec ha hd i (by omega) (endWord (addrBits I))
    simp only [save,List.length_nil,Nat.zero_add,Nat.one_mul,Saved]
    exact ⟨hw,hv,hx,hc⟩
  | cons op ps ih =>
    obtain ⟨j,g⟩ := op
    rw [List.length_cons] at hn
    let u := push A k n i (encode j g) d
    obtain ⟨hw,hv,hx,he,hc⟩ := push_spec ha hd i (by omega) (encode j g)
    have hi : u.2.1.val = i.val+1 := he
    obtain ⟨hw',hv',hx',hc'⟩ := ih (d := u.1) (i := u.2.1)
      (hd.trans_eq hw.size.symm) (by rw [hi]; omega)
    rw [hi] at hv' hx'
    simp only [save,Saved,List.length_cons]
    refine ⟨hw.trans hw',fun l hl => (hv' l (by omega)).trans (hv l hl),⟨?_,hx'⟩,?_⟩
    · intro h
      exact (hv' ⟨i.val,h⟩ (Nat.lt_succ_self _)).trans (hx h)
    · exact (congrArg₂ Nat.add hc hc').trans (by ring)

end DyadicRank.StoredSource
