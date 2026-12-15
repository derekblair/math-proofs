import MathProofs.KotzigProduct.Imports

/-! A section and an additive kernel embedding for reduction modulo m.
The section need not preserve addition. -/
namespace KotzigProduct
open Function SimpleGraph

noncomputable section

def high (m q : ℕ) [NeZero m] [NeZero q] : ZMod q →+ ZMod (m * q) where
  toFun a := ↑(m * a.val)
  map_zero' := by simp
  map_add' a b := by
    rw [ZMod.val_add, ← Nat.mul_mod_mul_left, ← ZMod.val_natCast, ZMod.natCast_zmod_val,
      Nat.mul_add, Nat.cast_add]

def low (m q : ℕ) : ZMod (m * q) →+* ZMod m :=
  ZMod.castHom (dvd_mul_right m q) (ZMod m)

def digit {m : ℕ} (q : ℕ) (x : ZMod m) : ZMod (m * q) := ↑x.val

theorem high_injective (m q : ℕ) [NeZero m] [NeZero q] : Injective (high m q) := by
  intro a b eq
  change (↑(m * a.val) : ZMod (m * q)) = ↑(m * b.val) at eq
  have e := congrArg ZMod.val eq
  rw [ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left a.val_lt (NeZero.pos m)),
    ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left b.val_lt (NeZero.pos m))] at e
  exact ZMod.val_injective q (Nat.mul_left_cancel (NeZero.pos m) e)

@[simp] theorem low_high (m q : ℕ) [NeZero m] [NeZero q] (x : ZMod q) :
    low m q (high m q x) = 0 := by
  change low m q ↑(m * x.val) = 0
  rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]

@[simp] theorem low_digit (m q : ℕ) [NeZero m] (x : ZMod m) :
    low m q (digit q x) = x := by
  rw [digit, map_natCast, ZMod.natCast_zmod_val]

variable {V : Type*} {q : ℕ}

private theorem double_injective (odd : Odd q) : Injective (fun x : ZMod q => x + x) := by
  obtain ⟨k,hk⟩ := odd
  have inv : (↑k + 1 : ZMod q) * 2 = 1 := calc
    _ = (↑(2 * k + 1) : ZMod q) + 1 := by push_cast; ring
    _ = 1 := by rw [← hk, ZMod.natCast_self, zero_add]
  intro x y e
  change x + x = y + y at e
  have h := congrArg (fun z => (↑k + 1 : ZMod q) * z) e
  simpa only [← two_mul, ← mul_assoc, inv, one_mul] using h

/-- The root inherits its core digit. All other digits alternate by depth. -/
def level (T : SimpleGraph V) (r : V) (b : ZMod q → ZMod q) (p : Equiv.Perm (ZMod q))
    (i : ZMod q) (v : V) : ZMod q := by
  classical
  exact if v = r then b i else if T.dist r v % 2 = 1 then p i else -p i

theorem level_injective (T : SimpleGraph V) {r v : V} (b : ZMod q → ZMod q)
    (p : Equiv.Perm (ZMod q)) (hv : v ≠ r) : Injective (fun i => level T r b p i v) := by
  intro i j e
  by_cases h : T.dist r v % 2 = 1 <;> apply p.injective <;> simpa [level, hv, h] using e

theorem level_diff_injective {T : SimpleGraph V} (ht : T.IsTree) (r : V)
    (b : ZMod q → ZMod q) (p w : Equiv.Perm (ZMod q)) (hw : ∀ i, w i = p i - b i)
    (odd : Odd q) (d : T.Dart) :
    Injective (fun i => level T r b p i d.snd - level T r b p i d.fst) := by
  have depth := ht.dist_eq_dist_add_one_of_adj r d.adj
  intro i j e
  by_cases h : d.fst = r
  · have ne := d.snd_ne_fst.trans_eq h
    rw [h, dist_self] at depth
    have ds : T.dist r d.snd = 1 := by omega
    apply w.injective
    simpa [level, h, ne, ds, hw] using e
  by_cases k : d.snd = r
  · rw [k, dist_self] at depth
    have df : T.dist r d.fst = 1 := by omega
    apply w.injective
    simpa [level, k, h, df, hw] using congrArg Neg.neg e
  apply p.injective
  apply double_injective odd
  by_cases par : T.dist r d.snd % 2 = 1
  · have other : T.dist r d.fst % 2 ≠ 1 := by omega
    simpa [level, h, k, par, other] using e
  · have other : T.dist r d.fst % 2 = 1 := by omega
    simpa [level, h, k, par, other] using congrArg Neg.neg e

end
end KotzigProduct
