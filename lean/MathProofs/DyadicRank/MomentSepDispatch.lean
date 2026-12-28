import MathProofs.DyadicRank.MomentSepRoute

/-! A single raw-input interface with one logical discovery
charge even on an immediate refusal. -/
noncomputable section
namespace DyadicRank.MomentSep
open Batch (bits)
open MomentDuo (Spec)
open MomentJoint (findHub)
open MomentTrial (base)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M z r : ℕ} {N : Input n} {o : Order (Fin n)} {w : Rows n p} {f : Flag n}

def solver (h i u p : ℕ) := max (rate h i u p)
  (max (MomentPacked.Cursor.fullRate h u p) (MomentJoint.rate h u p))

def combined (h i u p : ℕ) := solver h i u p + MomentJoint.searchRate h u p

def dispatch (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) :=
  let t := (plan o N M w).run s
  (t.1,t.2+base N*MomentJoint.searchRate (bits n) (bits M) p)

def Served (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) (z : ℕ) :=
  let v := plan o N M w
  Spec N M w s v.demand v.reach (z*combined (bits n) (bits (Arena.entries N)) (bits M) p)
    (dispatch o N M w s)

theorem include_search {x q a : ℕ} (hb : base N ≤ z) (hc : x+q ≤ z*a)
    (ha : a ≤ solver (bits n) (bits (Arena.entries N)) (bits M) p) :
    x+base N*MomentJoint.searchRate (bits n) (bits M) p+q ≤
      z*combined (bits n) (bits (Arena.entries N)) (bits M) p := by
  rw [Nat.add_right_comm,combined,Nat.mul_add z]
  exact Nat.add_le_add (hc.trans (Nat.mul_le_mul_left _ ha)) (Nat.mul_le_mul_right _ hb)

set_option maxHeartbeats 1500000 in
theorem dispatch_spec (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) (hz : (plan o N M w).units ≤ z) (s : Cells) :
    Served o N M w s z := by
  unfold Served dispatch
  unfold plan at hz ⊢
  by_cases h : 1 < (hubs N).card
  · simp only [ite_eq_left h] at hz ⊢
    have hb : base N ≤ z := (le_max_left _ _).trans hz
    obtain ⟨ha,ht,hc⟩ := priced hn hm hw hp hz s
    exact ⟨ha,ht,include_search (M := M) (p := p) hb hc (le_max_left _ _)⟩
  · simp only [ite_eq_right h] at hz ⊢
    cases he : findHub N with
    | none =>
      rw [he] at hz
      have hb : base N ≤ z := (Nat.le_add_right _ _).trans hz
      obtain ⟨ha,ht,hc⟩ := MomentPacked.Cursor.priced hn hm hw hp hz s
      exact ⟨ha,ht,include_search (M := M) (p := p) hb hc
        ((le_max_left _ _).trans (le_max_right _ _))⟩
    | some u =>
      rw [he] at hz
      have hb := (MomentJoint.base_le o N u M w).trans hz
      obtain ⟨ha,ht,hc⟩ := MomentJoint.priced hn hm hw (by omega) hz s
      exact ⟨ha,ht,include_search (M := M) (p := p) hb hc
        ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem previous (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) (s : Cells) :
    Served o N M w s (MomentJoint.selected o N M w) :=
  dispatch_spec hn hm hw hp (inherited o hn M w) s

theorem two_rows {v : Rows n 3} (hu : MomentTwin.Undirected N) (hn : ∀ x, x ∉ N x)
    (hm : 1 ≤ M) (hw : ∀ j, small M (v j)) (ht : MomentJoint.Two N) (h : Stair o N f r)
    (s : Cells) : Served o N M v s (8*Arena.entries N) :=
  dispatch_spec hn hm hw le_rfl (plan_stair hu hn ht h M v) s

end DyadicRank.MomentSep
