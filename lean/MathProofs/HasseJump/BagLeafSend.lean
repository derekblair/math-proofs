import MathProofs.HasseJump.BagLeafConsume
import MathProofs.HasseJump.BagLeafCompress
import MathProofs.HasseJump.BagLeafSlackRead

/-! # One outgoing record from the two incoming charges

The mask fixes the rounding parameter. Only a child with this same
mask can supply the tail of the new word.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior
open Finset Slack

variable {n K i : ℕ} {C B S : Area n} {x y : Option (Head n)} {p q : Slot n}
  {price : Area n → ℕ}

def mask : Head n → Area n
  | .tip D _ | .fork D _ _ _ => D

def Ready (price : Area n → ℕ) (K : ℕ) (h : Head n) := h.ready (price (mask h)) K

def send (price : Area n → ℕ) (K : ℕ) (C : Area n) (i : ℕ) :
    Option (Head n) → Option (Head n) → Head n
  | none, none => .tip C i
  | some h, none | none, some h => Head.unary (price C) K C i h
  | some h, some g => .fork C [i] h.target g.target

theorem unary_ready {h : Head n} (fit : C.card ≤ K) (m : i ∈ loads (price C) (K-C.card))
    (ok : Ready price K h) :
    Ready price K (Head.unary (price C) K C i h) ∧
      Raises (.fork C i h.target (.tip ∅ 0)) (Head.unary (price C) K C i h).target ∧
      Raises (Head.unary (price C) K C i h).target (.fork C i h.target (.tip ∅ 0)) := by
  cases h with
  | tip => exact ⟨⟨fit,singleton_mem m⟩,.refl _,.refl _⟩
  | fork D u l r =>
    by_cases eq : C = D
    · subst D
      have spec := Head.unary_spec (x := .fork C u l r) fit m ok
      simpa only [Ready,Head.unary,if_pos (rfl : C = C),Head.shorten,mask] using spec
    simp only [Head.unary,if_neg eq]
    exact ⟨⟨fit,singleton_mem m⟩,.refl _,.refl _⟩

theorem send_spec (fit : C.card ≤ K) (m : i ∈ loads (price C) (K-C.card))
    (l : ∀ h, x = some h → Ready price K h) (r : ∀ h, y = some h → Ready price K h) :
    Ready price K (send price K C i x y) ∧
      Raises (expandAt C i (x.map Head.target) (y.map Head.target)) (send price K C i x y).target ∧
      Raises (send price K C i x y).target (expandAt C i (x.map Head.target) (y.map Head.target)) := by
  cases x with
  | none =>
    cases y with
    | none => exact ⟨⟨fit,m⟩,.refl _,.refl _⟩
    | some h => exact unary_ready fit m (r h rfl)
  | some h =>
    cases y with
    | none => exact unary_ready fit m (l h rfl)
    | some => exact ⟨⟨fit,singleton_mem m⟩,.refl _,.refl _⟩

def raw (B S : Area n) (p q : Slot n) := (B \ S).card + load p + load q

def rounded (a K : ℕ) (B S : Area n) (p q : Slot n) :=
  roundUp a (K-(B ∩ S).card) (raw B S p q)

theorem rounded_spec (a : ℕ) (fit : B.card + load p + load q ≤ K) :
    raw B S p q ≤ rounded a K B S p q ∧
    rounded a K B S p q ∈ loads a (K-(B ∩ S).card) ∧
    (B ∩ S).card + rounded a K B S p q ≤ K := by
  have eq := card_sdiff_add_card_inter B S
  have cap : raw B S p q ≤ K-(B ∩ S).card := by unfold raw; omega
  have ok := roundUp_mem a cap
  refine ⟨le_roundUp _ _ _,ok,?_⟩
  unfold rounded
  have := (mem_loads.mp ok).1
  omega

end HasseJump.Frontier.Detour.Leaf.Port.Interior
