import MathProofs.DyadicRank.StoredSinkLinksBudget

/-! One offset word represents the composed scratch map of a live
collision frame. The capacity includes slot zero. At capacity one
the offset has width zero and no positive shift can be admitted. -/
noncomputable section
namespace DyadicRank.StoredOffset
open Arena (Word)
open Batch (bits lt_two_pow)
open Tape.Formula (File slot)
open StoredBuild.Block (shift)
variable {I : Type} {k u v s : ℕ}

structure Frame (k u : ℕ) where
  base : Word (bits k)
  room : base.val+u ≤ k

def root (k : ℕ) : Frame k k := ⟨⟨0,Nat.two_pow_pos _⟩,by simp⟩

def push (a : Frame k u) (hs : s ≤ 1) (hu : s+v ≤ u) : Frame k v × ℕ :=
  let b := Bits.adc (bits k) a.base.val 0 s
  have h : b.1+v ≤ k := by
    simp only [b,Bits.adc_spec _ _ 0 s a.base.isLt (Nat.two_pow_pos _) (by omega),Nat.add_zero]
    have := a.room
    omega
  (⟨⟨b.1,(show b.1 ≤ k by omega).trans_lt (lt_two_pow k)⟩,h⟩,b.2)

theorem push_spec (a : Frame k u) (hs : s ≤ 1) (hu : s+v ≤ u) :
    (push a hs hu).1.base.val = a.base.val+s ∧ (push a hs hu).2 = bits k := by
  simp only [push,Bits.adc_spec _ _ 0 s a.base.isLt (Nat.two_pow_pos _) (by omega),
    Nat.add_zero,and_self]

def locate (a : Frame k u) : File I u → File I k × ℕ
  | .inl i => (.inl i,1)
  | .inr i =>
    let b := Bits.adc (bits k) a.base.val i.val 0
    have h : b.1 < k+1 := by
      have hr := a.room
      have hi := (show i.val ≤ k by omega).trans_lt (lt_two_pow k)
      simp only [b,Bits.adc_spec _ _ _ 0 a.base.isLt hi (by decide),Nat.add_zero]
      omega
    (.inr ⟨b.1,h⟩,b.2+1)

def route (a : Frame k u) (i : File I u) := (locate a i).1

theorem locate_spec (a : Frame k u) (i : File I u) :
    route a i = shift k a.base.val i ∧ (locate a i).2 ≤ bits k+1 := by
  cases i with
  | inl i => exact ⟨rfl,Nat.le_add_left _ _⟩
  | inr i =>
    have hr := a.room
    have hi := (show i.val ≤ k by omega).trans_lt (lt_two_pow k)
    have hl : a.base.val+i.val < k+1 := by omega
    simp only [route,locate,Bits.adc_spec _ _ _ 0 a.base.isLt hi (by decide),
      Nat.add_zero,shift,slot,Nat.mod_eq_of_lt hl,le_refl,and_self]

theorem root_eq (I : Type) (k : ℕ) : route (I := I) (root k) = id := by
  funext i
  rw [(locate_spec _ _).1]
  cases i with
  | inl i => rfl
  | inr i => simp [shift,root,slot,Nat.mod_eq_of_lt i.isLt]

theorem compose (I : Type) (a : Frame k u) (hs : s ≤ 1) (hu : s+v ≤ u) :
    route (I := I) (push a hs hu).1 = route a ∘ shift u s := by
  funext i
  rw [Function.comp_apply,(locate_spec _ _).1,(locate_spec a _).1,(push_spec a hs hu).1]
  cases i with
  | inl i => rfl
  | inr i =>
    have hi : s+i.val < u+1 := by omega
    simp only [shift,slot,Nat.mod_eq_of_lt hi,Nat.add_assoc]

end DyadicRank.StoredOffset
