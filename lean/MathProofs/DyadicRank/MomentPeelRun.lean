import MathProofs.DyadicRank.MomentPeelPrice

/-! Exact admission on arbitrary tapes and a joint estimate for
the charge and the required capacity, also on every refusal. -/
noncomputable section
namespace DyadicRank.MomentPeel
open Batch (bits)
open MomentDuo (Spec)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M z : ℕ}

def Priced (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) (z : ℕ) :=
  Spec N M w s (request o N M w) (boundary o N M w)
    (z*rate (bits n) (bits M) p) (run o N M w s)

set_option maxHeartbeats 1500000 in
theorem priced {o : Order (Fin n)} {N : Input n} {w : Rows n p}
    (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p)
    (hz : units o N M w ≤ z) (s : Cells) : Priced o N M w s z := by
  have ht := total_le o N M w hz
  unfold Priced
  by_cases h : space n ≤ s.length
  · have hk := (scan_spec N h).2.1
    obtain ⟨ha,hb,hc⟩ := route_spec o N hn M w hm hw hp (scan N s).2.1
    rw [proceed o N M w s h]
    refine ⟨ha.trans (by rw [hk.size]),fun hr => MomentRediscover.carry hk
      (overlay n p hm) (hb (hr.trans_eq hk.size.symm)),?_⟩
    exact (Nat.add_assoc _ _ _).le.trans ((Nat.add_le_add_left hc _).trans ht)
  · have hf : ¬ request o N M w ≤ s.length :=
      fun he => h ((overlay n p hm).trans ((le_max_right _ _).trans ((span_le o N M w).trans he)))
    have hc : request o N M w ≤ budget o N M w :=
      (Nat.le_add_left _ _).trans (route_spec o N hn M w hm hw hp s).2.2
    have hb : 3*s.length+1 ≤ setup N p + moves n := by unfold moves; omega
    rw [short o N M w s (lt_of_not_ge h)]
    exact ⟨iff_of_false (fun g => g rfl) hf,fun hr => (hf hr).elim,(Nat.add_le_add hb hc).trans ht⟩

theorem run_spec (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p)
    (s : Cells) : Priced o N M w s (units o N M w) :=
  priced hn hm hw hp le_rfl s

theorem tail (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p)
    (s : Cells) (hs : request o N M w ≤ s.length) :
    ∃ z, (run o N M w s).1 = some z ∧ MomentReuse.Keeps (request o N M w) s z.tape := by
  obtain ⟨z,he,_,_,_,hk⟩ := (run_spec o N hn M w hm hw hp s).2.1 hs
  exact ⟨z,he,hk.size,fun j hj => hk.tail j ((span_le o N M w).trans hj)⟩

end DyadicRank.MomentPeel
