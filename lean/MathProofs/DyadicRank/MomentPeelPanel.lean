import MathProofs.DyadicRank.MomentSpliceStream
import MathProofs.DyadicRank.MomentTicketSlot

/-! Transfer a full column of words through the start of the
finite tape. Return the decoded column and the changed tape. -/
noncomputable section
namespace DyadicRank.MomentPeel
open Arena (Word)
open MomentSplice (atWord)
open MomentWire (Cells word dump load stamp sample)
open MomentReuse (Keeps)
variable {n b : ℕ} {s : Cells}

abbrev Pass (α : Type) := α × Cells × ℕ

def transfer (f : Fin n → Word b) (s : Cells) : Pass (Fin n → Word b) :=
  let u := stamp (dump (word b) (Array.ofFn f)) s
  let v := sample (n*b) u.1
  (fun i => atWord (load (word b) n v.1).1 i,u.1,u.2+v.2)

theorem decode (f : Fin n → Word b) :
    (fun i : Fin n => atWord (Array.ofFn f) i) = f := by
  funext i
  have hi : i.val < (Array.ofFn f).size := by rw [Array.size_ofFn]; exact i.isLt
  simp only [atWord,Array.getElem?_eq_getElem hi,Option.getD_some,Array.getElem_ofFn,Fin.eta]

theorem transfer_spec (f : Fin n → Word b) (hs : n*b ≤ s.length) :
    let y := transfer f s
    y.1 = f ∧ Keeps (n*b) s y.2.1 ∧ y.2.2 = 6*(n*b) := by
  let a := dump (word b) (Array.ofFn f)
  have he : a.length = n*b := by
    simp only [a,MomentWire.dump_size,Array.size_ofFn,word]
  have hw := MomentWire.stamp_eq a s (he.trans_le hs)
  have hl := MomentWire.stamp_length a s (he.trans_le hs)
  have ht := MomentWire.sample_image a (s.drop (n*b))
  rw [he] at hw ht
  have hr := MomentWire.load_dump (word b) (Array.ofFn f) []
  rw [Array.size_ofFn,List.append_nil] at hr
  change load (word b) n a = (Array.ofFn f,[]) at hr
  have hk := MomentReuse.replaced he (show (stamp a s).1 = a ++ s.drop (n*b)
    from congrArg Prod.fst hw) hl
  refine ⟨?_,hk,?_⟩
  · change (fun i : Fin n => atWord (load (word b) n (sample (n*b) (stamp a s).1).1).1 i) = f
    simp only [hw,ht,hr]
    exact decode f
  · change (stamp a s).2 + (sample (n*b) (stamp a s).1).2 = _
    simp only [hw,ht]
    omega

end DyadicRank.MomentPeel
