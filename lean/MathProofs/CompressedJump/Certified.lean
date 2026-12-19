import MathProofs.CompressedJump.Target
import MathProofs.CompressedJump.Cut

/-! # Checking the upper endpoint and transferring it to all queried targets -/
namespace CompressedJump

variable {α : Type*} [PartialOrder α] [DecidableLE α]

def Cut.accepts (c : Cut α) (x y : α) : Bool :=
  c.deleted x || c.deleted y || decide (x ≤ y) || decide (y ≤ x) ||
    ((c.group x).isSome && (c.group x == c.group y))

def Cut.check (c : Cut α) (u : List α) : Bool :=
  u.all fun x => u.all fun y => c.accepts x y

theorem Cut.valid_of_check {c : Cut α} {u : List α} (all : ∀ x, x ∈ u)
    (h : c.check u = true) : c.Valid := by
  intro x y hx hy xy yx
  have ok := List.all_eq_true.mp (List.all_eq_true.mp h x (all x)) y (all y)
  cases gx : c.group x with
  | none => simp [Cut.accepts, hx, hy, xy, yx, gx] at ok
  | some k =>
    simp [Cut.accepts, hx, hy, xy, yx, gx] at ok
    exact ⟨k, rfl, ok.symm⟩

variable [DecidableEq α] [DecidableLT α]

def certify (types : List α) (L : α → Nat) (d : Code α) (c : Cut α) : Bool :=
  verify types L (scan none d) d && c.check types &&
    decide (c.packed d ≤ scan none d + c.groups (skeleton d))

theorem certify_sound {types : List α} (all : ∀ x, x ∈ types) {L : α → Nat}
    {d : Code α} {c : Cut α} (ok : certify types L d c = true) :
    Fits L (decode d) ∧ jumps (decode d) = scan none d ∧
      ∀ w, Fits L w → jumps w ≤ scan none d := by
  simp only [certify, Bool.and_eq_true, decide_eq_true_eq, verify_iff types all] at ok
  obtain ⟨⟨⟨hd,hs⟩,hc⟩,ht⟩ := ok
  exact ⟨hd, hs, fun _ hw => Cut.maximum (Cut.valid_of_check all hc) d hd ht hw⟩

/-- A successful certificate decides all targets at or above the given
quotient score, with bounds on both the number and width of factors. -/
theorem certified_targets {L : α → Nat} (pos : ∀ x, 0 < L x) (u : List α)
    (hu : Legal u) (nd : u.Nodup) (all : ∀ x, x ∈ u)
    (d : Code α) (c : Cut α) (ok : certify u L d c = true)
    (b : Nat) (hb : 1 ≤ b) (hn : Narrow b d) (t : Nat) (lo : jumps u ≤ t) :
    (∃ w, Fits L w ∧ jumps w = t) ↔
    t ≤ scan none d ∧
      ∃ e : Code α, Narrow b e ∧ e.length ≤ d.length + 1 + 2*u.length ∧
        verify u L t e = true := by
  obtain ⟨hd, _, upper⟩ := certify_sound all ok
  constructor
  · rintro ⟨w, hw, ht⟩
    have hi : t ≤ scan none d := ht ▸ upper w hw
    obtain ⟨e, he, hl, hf, hs⟩ := quotient_target pos u d t b hu nd all lo hi hd hb hn
    exact ⟨hi, e, he, hl, (verify_iff u all L t e).mpr ⟨hf, by rw [scan_eq] at hs; exact hs⟩⟩
  · rintro ⟨_, e, _, _, hv⟩
    exact ⟨decode e, (verify_iff u all L t e).mp hv⟩

end CompressedJump
