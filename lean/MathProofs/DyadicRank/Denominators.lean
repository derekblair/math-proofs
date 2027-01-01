import MathProofs.DyadicRank.FromLists

/-! A single set of primes works for every directed sibling block.
Bound the product of all the excluded determinants using the sum of
row counts at a level, including empty and singleton intervals. -/
noncomputable section
namespace DyadicRank.Sparse
open Finset Hier

variable {V : Type} [Fintype V] [DecidableEq V]

def common (N : V → List V) : ℕ → List V → ℕ
  | 0, _ => 1
  | d+1, vs =>
    let l := left vs
    let r := right vs
    (common N d l * common N d r) *
      ((denominator N l.toFinset r.toFinset).natAbs *
       (denominator N r.toFinset l.toFinset).natAbs)

theorem common_pos (N : V → List V) (d : ℕ) (vs : List V) :
    0 < common N d vs := by
  have hn (s t : Finset V) : 0 < (denominator N s t).natAbs :=
    Int.natAbs_pos.mpr (plan_det _ _)
  induction d generalizing vs with
  | zero => exact Nat.one_pos
  | succ d ih => exact Nat.mul_pos (Nat.mul_pos (ih _) (ih _)) (Nat.mul_pos (hn _ _) (hn _ _))

def perRow (V : Type) [Fintype V] := Nat.clog 2 (Fintype.card V) + Nat.clog 2 (limit V)

theorem denominator_le (N : V → List V) (l r : List V) :
    (denominator N l.toFinset r.toFinset).natAbs ≤ 2^(perRow V * l.length) := by
  let R := support N l.toFinset r.toFinset
  let u := (plan R (listing l.toFinset)).ids
  have hc : u.card ≤ l.toFinset.card := by simpa only [Fintype.card_coe] using card_le_univ u
  have ht := Gram.det_bound (gram R u) (limit V) (gram_bound _ _)
  rw [Fintype.card_coe, ← Int.natCast_natAbs] at ht
  refine (Int.ofNat_le.mp ht).trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) ((Gram.cap_bits _ _).trans ?_)))
  exact Nat.mul_le_mul (Nat.add_le_add_right
    (Nat.clog_mono_right 2 (hc.trans (card_le_univ _))) _) (hc.trans l.toFinset_card_le)

theorem common_bits (N : V → List V) (d : ℕ) (vs : List V) :
    Nat.clog 2 (common N d vs) ≤ d * perRow V * vs.length := by
  induction d generalizing vs with
  | zero => simp [common]
  | succ d ih =>
    have hh (l : List V) := (Nat.le_pow_clog (by decide : 1 < 2) (common N d l)).trans
      (Nat.pow_le_pow_right (by decide) (ih l))
    apply Nat.clog_le_of_le_pow
    simp only [common]
    refine (Nat.mul_le_mul (Nat.mul_le_mul (hh _) (hh _))
      (Nat.mul_le_mul (denominator_le N _ _) (denominator_le N _ _))).trans_eq ?_
    rw [← pow_add, ← pow_add, ← pow_add, ← mul_add, ← mul_add, ← List.length_append, join,
      Nat.succ_mul, add_mul]

private theorem safe {p : ℕ} (hp : Nat.Prime p) (N : V → List V) (s t : Finset V)
    (h : p.Coprime (denominator N s t).natAbs) : (denominator N s t : ZMod p) ≠ 0 := by
  intro e
  exact hp.coprime_iff_not_dvd.mp h (Int.natCast_dvd_natCast.mp
    (Int.dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e)))

theorem build_mod (N : V → List V) (d : ℕ) (vs : List V) (p : ℕ) [hp : Fact p.Prime]
    (hg : p.Coprime (common N d vs)) :
    Holds (edge (ZMod p) N) d vs (buildOver (ZMod p) N d vs) := by
  induction d generalizing vs with
  | zero => exact fun _ _ _ _ => rfl
  | succ d ih =>
    simp only [common, Nat.coprime_mul_iff_right] at hg
    obtain ⟨⟨hl,hr⟩,hx,hy⟩ := hg
    exact ⟨ih _ hl, ih _ hr, asStrip_ok _ _ _ _ (safe hp.out _ _ _ hx),
      asStrip_ok _ _ _ _ (safe hp.out _ _ _ hy)⟩

end DyadicRank.Sparse
