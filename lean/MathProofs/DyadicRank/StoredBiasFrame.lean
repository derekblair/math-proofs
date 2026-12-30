import MathProofs.DyadicRank.StoredBiasWord
import MathProofs.DyadicRank.JointRecovery

/-! Replace the final decoder, preserving the two parts of each
local charge and the frame's common costs. The equality records the
unused columns of the old, wider decoder separately. -/
noncomputable section
namespace DyadicRank.StoredBias
open Radix.Joint (Frame)
open Arena (Word)
variable {I W : Type} {h k B : ℕ}

theorem slot_spec (s : Frame I W) (i : I) (hb : B < 2^h) (hk : h+1 ≤ k)
    (hx : (s.slots i).value < 2^k) (hz : |(Radix.Joint.decode k B s i).1| ≤ (B : ℤ)) :
    let a := s.slots i
    let u := encode h (invert h B).1 a.value
    u.1 = Cache.bias h (Radix.Joint.decode k B s i).1 ∧
      a.columns + u.2 + (k-(h+1)) = (Radix.Joint.decode k B s i).2 := by
  have hl : B < 2^k := hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have he : Radix.Joint.decode k B s i =
      (((s.slots i).value : ℤ)-B,(s.slots i).columns+k) := by
    simp only [Radix.Joint.decode,Wide.finish_spec k B _ hx hl]
  rw [he] at hz
  have hy : (s.slots i).value ≤ 2*B := by
    have hu : ((s.slots i).value : ℤ)-B ≤ (B : ℤ) := (abs_le.mp hz).2
    omega
  dsimp only
  rw [he,encode_spec hb hy]
  exact ⟨rfl,by omega⟩

variable [Fintype I]

def «seal» (h B : ℕ) (s : Frame I W) : (I → Word (h+1)) × ℕ :=
  let m := invert h B
  let u := fun i => encode h m.1 (s.slots i).value
  (fun i => (u i).1,s.openings+s.common+
    (∑ i, ((s.slots i).queries+((s.slots i).columns+(u i).2))) + m.2)

theorem seal_spec (s : Frame I W) (hb : B < 2^h) (hk : h+1 ≤ k)
    (hx : ∀ i, (s.slots i).value < 2^k)
    (hz : ∀ i, |(Radix.Joint.close k B s).1 i| ≤ (B : ℤ)) :
    let a := «seal» h B s
    let d := Radix.Joint.close k B s
    (∀ i, a.1 i = Cache.bias h (d.1 i)) ∧
      a.2 + Fintype.card I*(k-(h+1)) = d.2+h := by
  have ht (i : I) := slot_spec s i hb hk (hx i) (hz i)
  refine ⟨fun i => (ht i).1,?_⟩
  have hc : Fintype.card I*(k-(h+1)) = ∑ _i : I, (k-(h+1)) := by
    simp only [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul]
  dsimp only [«seal»,Radix.Joint.close]
  rw [Nat.add_right_comm,show (invert h B).2 = h from congrArg Prod.snd (invert_spec hb),
    hc,Nat.add_assoc (s.openings+s.common),← Finset.sum_add_distrib]
  refine congrArg (· + h) (congrArg (s.openings+s.common+·) ?_)
  exact Finset.sum_congr rfl fun i _ => (Nat.add_assoc _ _ _).trans
    (congrArg ((s.slots i).queries+·) (ht i).2)

end DyadicRank.StoredBias
