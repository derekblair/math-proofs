import MathProofs.DyadicRank.ProgramSweep
import MathProofs.DyadicRank.ProgramStorage

/-! Initialise exactly one record per gate plus one stop cell, then
write the program into that bank. The length is supplied by the
compiler. All addresses through the excluded end fit. -/
noncomputable section
namespace DyadicRank.StoredRam
open Arena (Word narrow narrow_ok)
open Batch (bits lt_two_pow)
open Tape (Code)
open Tape.Ram
variable {I : Type} [Fintype I] {q b : ℕ}

def width (l : ℕ) := bits (l+1)

def stage (q b : ℕ) (ps : Code I) :=
  let L := width ps.length
  let m := newStore I b (narrow L (ps.length+1))
  let z := prepareMinus b q
  let u := sealProgram (writeList z.1 ps (L := L) ⟨m.1,narrow L 0,0⟩)
  (u.1,m.2+z.2+u.2)

def stageCost (b a l : ℕ) :=
  let L := width l
  (l+1)*initRate b a L + (L+1) + (b+2) + (l*writeRate b a L + framePort b a L)

theorem stage_spec [Fact q.Prime] (hq : q ≤ 2^b) (ps : Code I) :
    let u := stage q b ps
    u.1.size = ps.length+1 ∧ Loaded (prepareMinus b q).1 u.1 0 ps ∧
      u.2 = stageCost b (addrBits I) ps.length := by
  let L := width ps.length
  let d := narrow L (ps.length+1)
  let m := newStore I b d
  have ht : ps.length+1 < 2^L := lt_two_pow _
  have hd : d.val = ps.length+1 := narrow_ok _ _ ht
  have hz : (narrow L 0).val = 0 := narrow_ok _ _ (by positivity)
  have hm : m.1.size = ps.length+1 := (newStore_spec I b d).1.trans hd
  have hc : m.2 = (ps.length+1)*initRate b (addrBits I) L + (L+1) := by
    rw [show m.2 = _ from (newStore_spec I b d).2,hd]
  have h := writeList_spec (prepareMinus b q).1 ps (L := L) ⟨m.1,narrow L 0,0⟩
    (by simp only [hm,hz,zero_add,Nat.lt_succ_self]) (hm.trans_lt ht)
  refine ⟨h.1.trans hm,?_,?_⟩
  · have loaded := h.2.1
    dsimp only at loaded
    rw [hz] at loaded
    exact loaded
  · exact (congrArg₂ Nat.add (congrArg₂ Nat.add hc (prepareMinus_spec hq).2)
      h.2.2.2).trans (by simp only [zero_add,stageCost,L]; rfl)

end DyadicRank.StoredRam
