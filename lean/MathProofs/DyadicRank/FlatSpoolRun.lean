import MathProofs.DyadicRank.FlatSpoolStep
import MathProofs.DyadicRank.FlatInPlaceHistory

/-! A history pays for the number of cells actually initialized
once, even though a later growth pass can cross these cells again. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word narrow)
open Slab (Bank)
open Online (State)
variable {v : State} {t : Demand} {ops : List Op} {F : ℕ}

def execute : Deck → List Op → Deck × ℕ
  | a, [] => (a,0)
  | a, op::os =>
    let u := action a op
    let r := execute u.1.2 os
    (r.1,u.2+r.2)

theorem execute_spec (h : Valid v t) (ho : positive ops)
    (hf : (drive v ops).1.data.size ≤ F) :
    let r := drive v ops
    let u := execute (view v) ops
    u.1 = view r.1 ∧ u.2 ≤ price F*r.2.1 + (ops.length*(3*F)+r.2.2) := by
  induction ops generalizing v t with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons op os ih =>
    obtain ⟨hx,hy,_⟩ := Online.split_step (t := t) ho
    obtain ⟨_,e,_,_,f,_⟩ := h.edit_spec op hx
    obtain ⟨_,_,_,g,_⟩ := e.run hy
    have hs : (edit v op).1.2.data.size ≤ F :=
      (le_max_left _ _).trans (g.size.symm.trans_le hf)
    have hl := f.size.symm.trans_le hs
    obtain ⟨_,he,hc⟩ := action_spec v op ((le_max_left _ _).trans hl)
      ((le_max_right _ _).trans hl)
    obtain ⟨hr,hp⟩ := ih e hy hf
    simp only [execute,drive,he,List.length_cons,Nat.succ_mul]
    refine ⟨hr,(Nat.add_le_add hc hp).trans_eq ?_⟩
    rw [Nat.mul_add]
    omega

def tapeLimit (ops : List Op) :=
  let f := footprint ops
  price f * allowance ops + (ops.length*(3*f)+f)

def runTape (ops : List Op) := execute ⟨0,0,[]⟩ ops

theorem runTape_spec (ho : positive ops) :
    let r := runTape ops
    r.1 = view (drive (beginAt #[]) ops).1 ∧
      r.1.tape.length = footprint ops ∧ r.2 ≤ tapeLimit ops := by
  obtain ⟨hs,hu,_⟩ := from_zero ho
  obtain ⟨_,_,_,_,_,hp⟩ := history #[] ho
  have h : Valid (beginAt #[]) start := initial_valid #[]
  obtain ⟨he,hc⟩ := execute_spec h ho hs.le
  refine ⟨he,?_,hc.trans ?_⟩
  · change (execute (view (beginAt #[])) ops).1.tape.length = _
    simp only [he,view,Array.length_toList]
    exact hs
  · rw [hu]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hp) _

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
