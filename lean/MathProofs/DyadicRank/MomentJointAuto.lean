import MathProofs.DyadicRank.MomentJointRun

/-! The caller supplies neither a hub nor a partition. Without a
universal row retain the full component search. The discovery of
distinct degrees is charged at a logical survey and scan rate. -/
noncomputable section
namespace DyadicRank.MomentJoint
open Batch (bits)
open MomentDuo (Spec)
open MomentTrial (base)
open MomentWire (Cells)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M z : ℕ} {N : Input n} {o : Order (Fin n)} {w : Rows n p}

def selected (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  match findHub N with
  | none => MomentDensity.units o N M w
  | some u => coefficient o N u M w

def demand (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  match findHub N with
  | none => MomentDensity.request o N M w
  | some u => request o N u M w

def reach (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  match findHub N with
  | none => MomentDensity.boundary o N M w
  | some u => boundary o N u M w

theorem no_loss (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) :
    selected o N M w ≤ MomentDensity.units o N M w := by
  unfold selected
  cases h : findHub N with
  | none => exact le_rfl
  | some u =>
    rw [(MomentDensity.unchanged o M w (joined hn h)).1]
    exact min_le_left _ _

theorem at_hub {u : Fin n} {f : Fin n → Bool} (hs : propose N 2 = some (u,f))
    (o : Order (Fin n)) (M : ℕ) (w : Rows n p) :
    selected o N M w ≤ units o N u f M w := by
  cases he : findHub N with
  | none => simp [propose,he] at hs
  | some v =>
    rw [propose,he,Option.map_some] at hs
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    rw [selected,he]
    exact min_le_right _ _

def searchRate (h v p : ℕ) := MomentScout.rate h v p + MomentDuo.lookupRate h p
def fullRate (h v p : ℕ) := max (MomentPacked.rate h v p) (rate h v p) + searchRate h v p

def execute (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) :
    MomentChoice.Reply n M p :=
  let t := match findHub N with
    | none => MomentPacked.run o N M w s
    | some u => run o N u M w s
  (t.1,t.2+base N*searchRate (bits n) (bits M) p)

def Priced (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) (z : ℕ) :=
  Spec N M w s (demand o N M w) (reach o N M w)
    (z*fullRate (bits n) (bits M) p) (execute o N M w s)

theorem allowance {x r q : ℕ} (hb : base N ≤ z) (hx : x+q ≤ z*r)
    (hr : r ≤ max (MomentPacked.rate (bits n) (bits M) p) (rate (bits n) (bits M) p)) :
    x+base N*searchRate (bits n) (bits M) p+q ≤ z*fullRate (bits n) (bits M) p := by
  rw [Nat.add_right_comm,fullRate,Nat.mul_add z]
  exact Nat.add_le_add (hx.trans (Nat.mul_le_mul_left _ hr)) (Nat.mul_le_mul_right _ hb)

set_option maxHeartbeats 1500000 in
theorem auto_price (hn : ∀ x, x ∉ N x) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p)
    (hz : selected o N M w ≤ z) (s : Cells) : Priced o N M w s z := by
  unfold selected at hz
  unfold Priced execute demand reach
  cases he : findHub N with
  | none =>
    rw [he] at hz
    have hb : base N ≤ z := (Nat.le_add_right _ _).trans hz
    obtain ⟨ha,hu,hc⟩ := MomentPacked.priced hn hm hw hp hz s
    exact ⟨ha,hu,allowance (M := M) (p := p) hb hc (le_max_left _ _)⟩
  | some u =>
    rw [he] at hz
    have hb := (base_le o N u M w).trans hz
    obtain ⟨ha,hu,hc⟩ := priced hn hm hw hp hz s
    exact ⟨ha,hu,allowance (M := M) (p := p) hb hc (le_max_right _ _)⟩

theorem execute_spec (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) (s : Cells) :
    Priced o N M w s (MomentDensity.units o N M w) :=
  auto_price hn hm hw hp (no_loss o N hn M w) s

end DyadicRank.MomentJoint
