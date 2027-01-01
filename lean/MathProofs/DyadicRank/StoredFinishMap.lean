import MathProofs.DyadicRank.StoredFinishSweep

/-! Charge exactly one read and one write of the shared span, plus
the queries of the word operation. No snapshot of its input is needed. -/
noncomputable section
namespace DyadicRank.StoredFinish
open Arena (Word)
open StoredReserve (Files Program localRun)
open StoredTranslate (Block chain chain_run Runs)
open MomentPacked (view)
variable {ws : List ℕ} {s k w A C : ℕ} {f : Files ws}

set_option maxHeartbeats 1500000 in
theorem sweep_run (src : Block ws s k) (dst : Block ws s w)
    (ht : dst.slot = src.slot) (hw : w ≤ k) (hf : Sized f)
    (x : Fin s → Word k) (y : Fin s → Word w)
    (hx : ∀ i, view 0 s k (f src.slot) i = x i)
    (op : Fin s → Word k → Program ws (Word w))
    (hop : ∀ g, Apart src.slot f g → ∀ i,
      localRun A (op i (x i)) g = (y i,g,C))
    (j : ℕ) (hj : j ≤ s) :
    ∃ g, Frontier src.slot f g j x y ∧
      localRun A (sweep src dst op j) f =
        ((),g,j*(src.rate A+C+dst.rate A)) := by
  induction j with
  | zero =>
    refine ⟨f,⟨hf,fun _ _ => rfl,fun i hi => by omega,fun i _ => hx i⟩,?_⟩
    rw [sweep,localRun,Nat.zero_mul]
  | succ j ih =>
    have h : j < s := hj
    let i : Fin s := ⟨j,h⟩
    obtain ⟨g,hg,hr⟩ := ih h.le
    have hd : 0+s*w ≤ ws[src.slot.val] :=
      dst.room.trans_eq (congrArg (fun i : Fin ws.length => ws[i.val]) ht)
    refine ⟨_,hg.next h hw hd,?_⟩
    rw [sweep,dite_eq_left h,chain_run,hr]
    dsimp only
    rw [chain_run,Block.get_run]
    dsimp only
    rw [hg.unread i le_rfl,chain_run,hop g hg.rest i]
    dsimp only
    rw [Block.put_run,ht]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    dsimp only
    ring

theorem map_run (src : Block ws s k) (dst : Block ws s w)
    (ht : dst.slot = src.slot) (hw : w ≤ k) (hf : Sized f)
    (x : Fin s → Word k) (y : Fin s → Word w)
    (hx : ∀ i, view 0 s k (f src.slot) i = x i)
    (op : Fin s → Word k → Program ws (Word w))
    (hop : ∀ g, Apart src.slot f g → ∀ i,
      localRun A (op i (x i)) g = (y i,g,C)) :
    ∃ g, (∀ i, view 0 s w (g dst.slot) i = y i) ∧
      Runs A f (sweep src dst op s) () g (s*(src.rate A+C+dst.rate A)) := by
  obtain ⟨g,hg,hr⟩ := sweep_run src dst ht hw hf x y hx op hop s le_rfl
  exact ⟨g,fun i => by rw [ht]; exact hg.ready i i.isLt,_,le_rfl,hr⟩

end DyadicRank.StoredFinish
