import MathProofs.DyadicRank.StoredBodyPlace
import MathProofs.DyadicRank.StoredLiftGraph

/-! A repeated destination adds to the same packed word. Multiplying
that word by its original weight gives the controller observation. -/
noncomputable section
namespace DyadicRank.StoredBody
open StoredBit.Stream (get set field set_spec bump)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredBit StoredLift
variable {q n p w : ℕ} {b : Bank}

def pick (x : Site) (a : ZMod q) : Weight q := fun y => if y = x then a else 0

theorem deposit_read [NeZero q] (hq : q < 2^w) {xs : Updates q} (h : bounded p n xs)
    (hb : ((p+2)*n+1)*w ≤ b.size) {x : Site} (hx : inside p n x) (a : ZMod q) :
    a * field q w (deposit w n xs b).1 (offset n x+1) =
      a * field q w b (offset n x+1) + applyTo (pick x a) xs := by
  induction xs generalizing b with
  | nil => simp [deposit,applyTo]
  | cons z xs ih =>
    obtain ⟨y,g⟩ := z
    have hy : inside p n y := h _ List.mem_cons_self
    have hk := Nat.succ_le_succ (offset_lt hy)
    obtain ⟨hs,hv,ho⟩ := set_spec ((Nat.mul_le_mul_right w hk).trans hb)
      ((ZMod.val_lt (field q w b (offset n y+1)+g)).trans hq)
    have he := ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) (hb.trans_eq hs.symm)
    simp only [deposit,bump,he,applyTo,pick]
    by_cases e : y = x
    · subst y
      rw [ite_eq_left rfl,field,hv,ZMod.natCast_zmod_val,mul_add,add_assoc]
    · have hne : offset n x + 1 ≠ offset n y + 1 :=
        fun eq => e ((offset_eq hx hy).mp (Nat.succ.inj eq)).symm
      rw [ite_eq_right e,zero_mul,zero_add,field,ho _ hne]
      rfl

def pack (w p n : ℕ) (y : ZMod q × Updates q) (b : Bank) :=
  let m := (p+2)*n
  let t := deposit w n y.2 (reset w m (set w b 0 y.1.val))
  (t.1, m+1+t.2)

def key (j : Pattern.Role p × Fin n) : Site := (number j.1,j.2.val)

theorem key_fit (j : Pattern.Role p × Fin n) : inside p n (key j) := by
  refine ⟨?_,j.2.isLt⟩
  rcases j with ⟨_|(_|i),x⟩ <;> simp [key,number]

theorem pack_spec [NeZero q] (hq : q < 2^w) (v : Weight q) (y : ZMod q × Updates q)
    (h : bounded p n y.2) (hb : ((p+2)*n+1)*w ≤ b.size) :
    let t := pack w p n y b
    t.1.size = b.size ∧ t.2 = (p+2)*n+1+2*y.2.length ∧
    field q w t.1 0 = y.1 ∧
    ∀ j : Pattern.Role p × Fin n,
      v (key j) * field q w t.1 (offset n (key j)+1) = applyTo (direction v j) y.2 := by
  obtain ⟨hs,hv,_⟩ := set_spec ((Nat.mul_le_mul_right w
    (show 0+1 ≤ (p+2)*n+1 by omega)).trans hb) ((ZMod.val_lt y.1).trans hq)
  obtain ⟨hr,he⟩ := reset_spec _ (hb.trans_eq hs.symm)
  have hb' := hb.trans_eq (hr.trans hs).symm
  obtain ⟨hd,hl,hz⟩ := deposit_size hq h hb'
  refine ⟨hd.trans (hr.trans hs),congrArg (_ + ·) hl,?_,fun j => ?_⟩
  · simp only [pack,field,hz,he,lt_self_iff_false,false_and,ite_false,hv,ZMod.natCast_zmod_val]
  · have hx := key_fit j
    have hk := offset_lt hx
    have huv := deposit_read hq h hb' hx (v (key j))
    rw [show field q w (reset w ((p+2)*n) (set w b 0 y.1.val)) (offset n (key j)+1) = 0 by
      rw [field,he,ite_eq_left (by omega),Nat.cast_zero],mul_zero,zero_add] at huv
    exact huv

end DyadicRank.StoredBody
