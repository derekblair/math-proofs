import MathProofs.DyadicRank.MomentWirePrice

/-! From the keyed plan to signed entries read off a finite tape.
The tapes carry the sweep state, initial prime word and final output.
The transient calculation and the directory use the earlier logical model. -/
noncomputable section
namespace DyadicRank.MomentWire
open Batch (bits)
open MomentKey (program)
open Cache (readInts)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p g : ℕ}

theorem preparation (o : Order (Fin n)) (N : Input n) (M p : ℕ)
    (hl : (program o N p).expr.size ≤ (n+1)*g) :
    prepare o N M p + MomentSingle.charge n (length o N p) M p ≤
      MomentKey.price n (Arena.entries N) (bits n) g (bits M) p := by
  have hc := (MomentSingle.charge_bound n _ M p (MomentShore.count_digits hl)).trans
    (MomentShore.absorb hl (bits M) p)
  rw [prepare,length_eq,Nat.add_assoc,Nat.add_assoc]
  exact Nat.add_le_add (MomentKey.cost_le o N p hl)
    (Nat.add_le_add (MomentLevel.directory_cost o N)
      (Nat.add_le_add (MomentEmit.fee_bound M (MomentEmit.sizeUp_ok _) hl) hc))

theorem need_le (o : Order (Fin n)) (N : Input n) (M p : ℕ)
    (hl : (MomentShore.program o N p).size ≤ (n+1)*g) :
    need o N M p ≤ workLimit n (bits n) g (bits M) p := by
  have hh : length o N p ≤ (n+1)*g := by rw [length_eq,MomentKey.length_eq]; exact hl
  exact space_le M p (min_le_right _ _) hh

set_option maxHeartbeats 1600000 in
theorem run_spec (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hl : (MomentShore.program o N p).size ≤ (n+1)*g) {s t : Cells}
    (hs : need o N M p ≤ s.length) (ht : port n M p ≤ t.length) :
    let y := run o N M w s t
    (∃ z, y.1 = some z ∧ readInts (Role p) (Fin n) z.data = Matrix.of (Pinned.entry N w) ∧
      z.data.size = (2+p)*n ∧ z.tape = dump (word _) z.data ++ t.drop (answerBits n M p) ∧
      z.tape.length = t.length) ∧
    y.2 ≤ price n (Arena.entries N) (bits n) g (bits M) p := by
  have he := length_eq o N p
  have hk : cap o N p ≤ length o N p := min_le_right _ _
  have hp : (program o N p).expr.peak ≤ cap o N p :=
    le_min (MomentKey.peak_le o N p) ((MomentSingle.peak_le_size _).trans_eq he.symm)
  have hx := (MomentKey.length_eq o N p).le.trans hl
  have hf := preparation o N M p hx
  have hu := passes_le M p hk (he.le.trans hx)
  obtain ⟨ha,hb,hc,hd,hy⟩ := serve_spec o N hn M _ (MomentKey.agrees o N p)
    (MomentKey.simple o N p) hp hk he.ge w hm hw hs ht
  have htst := (test_eq _ _ _ _).mpr ⟨hs,ht⟩
  simp only [run,ite_eq_left htst,test_cost,min_eq_left hs,min_eq_left ht]
  refine ⟨⟨_,rfl,ha,hb,hc,hd⟩,?_⟩
  refine (Nat.add_le_add_left hy _).trans (le_trans ?_ (Nat.add_le_add hf hu))
  unfold passes need
  omega

end DyadicRank.MomentWire
