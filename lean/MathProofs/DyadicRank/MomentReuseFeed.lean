import MathProofs.DyadicRank.MomentReuseTail

/-! The invariant on the workspace follows the same prime sweep
that computes the coordinates. No replay of the bank is needed. -/
noncomputable section
namespace DyadicRank.MomentReuse
open MomentWire (Cells feed openBank exchange_eq image_size)
open MomentEmit (footprint)
open MomentSingle (Expr Agrees)
open Sieve Sieve.Pinned
open Radix.Joint (Feed sweep update start sweep_eq scan scan_cons)
variable {n p K L b M : ℕ}

set_option maxHeartbeats 1000000 in
theorem feed_keeps {N : Route.Input n} {f : Expr n p} (ha : Agrees f N)
    (hf : Tape.Ram.SimpleFormula f) (hp : f.peak ≤ K) (hl : f.size ≤ L)
    (w : Rows n p) (hw : ∀ j, small M (w j)) (q : Radix.PrimeTape.Entry) (hq : q.val ≤ 2^b)
    (s : Cells) (hs : footprint n K L p b ≤ s.length) :
    Keeps (footprint n K L p b) s (feed K L b M f w q s).work := by
  let : Fact q.val.Prime := ⟨q.property⟩
  let x := weights (ZMod q.val) w
  have hx : (fun j => (convertWeight b q.val M w j).1) = Tape.Words.regs x :=
    funext fun j => congrArg Prod.fst (convertWeight_spec hq w hw j)
  have hm := (MomentWire.openBank_eq hs).1
  obtain ⟨hy,_⟩ := MomentEmit.sweep_spec hq ha hf hp hl x
    (m := (openBank n K L p b s).1) hm
  obtain ⟨_,hz,ht,_⟩ := exchange_eq hy hs
  simp only [feed,hx]
  exact replaced (image_size hy) ht hz

theorem sweep_keeps {I : Type} {qs : List ℕ} {t F : ℕ} (k B : ℕ) (f : Feed I Cells)
    {s : Cells} (hs : F ≤ s.length) (h : ∀ q ∈ qs, q.Prime) (hb : ∀ q ∈ qs, q ≤ 2^b)
    (ht : qs.length = t) (old : Arena.Word (b*t))
    (hf : ∀ q : Radix.PrimeTape.Entry, q.val ≤ 2^b →
      ∀ u : Cells, F ≤ u.length → Keeps F u (f q u).work) :
    Keeps F s (sweep (update b k B f) (start I s) h hb ht old).work := by
  rw [sweep_eq]
  change Keeps F s (scan b k B f s qs).work
  clear ht old
  induction qs with
  | nil => exact Keeps.refl _ _
  | cons q qs ih =>
    have hp := h q List.mem_cons_self
    have hu := ih (fun i hi => h i (List.mem_cons_of_mem q hi))
      (fun i hi => hb i (List.mem_cons_of_mem q hi))
    rw [scan_cons _ _ _ _ _ _ hp]
    exact hu.step (hf ⟨q,hp⟩ (hb q List.mem_cons_self) _ (hs.trans_eq hu.size.symm))

end DyadicRank.MomentReuse
