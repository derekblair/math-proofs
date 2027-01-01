import MathProofs.DyadicRank.StoredPoolIndex

/-! In a deficient scan, only a prefix of the identifier array is
defined. Locate it in transcript order. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Lookup (Packed)

variable {q w names src dst out top : ℕ} {t : Shore} {N : Rows} {b : Bank} {xs : List ℕ}

theorem names_packed {l : Frame} {r : ℕ} {es : List Record}
    (ho : Output l.a (peek l b) r xs es) :
    Packed (start l (.idSlot r)) l.w b xs := by
  induction xs generalizing es r with
  | nil => simp [Packed]
  | cons x xs ih =>
    cases es with
    | nil => exact False.elim ho
    | cons e es =>
      rw [Output] at ho
      refine Emit.packed_cons.mpr ⟨ho.1.name,?_⟩
      rw [show start l (.idSlot r)+l.w = start l (.idSlot (r+1)) by
        simp only [start,word,Nat.mul_add,Nat.mul_one,Nat.add_assoc]]
      exact ih ho.2

def keep (q : ℕ) (N : Rows) (t : Shore) (xs : List ℕ) :=
  pick q t xs (keys N t xs)

theorem keep_le (q : ℕ) (N : Rows) (t : Shore) (xs : List ℕ) :
    (keep q N t xs).length ≤ xs.length :=
  ((pick_selects q).smaller_pool N t xs (keys N t xs)).1

def relocate (q : ℕ) (t : Shore) (a src names dst out w : ℕ) (b : Bank) : Emit.Sent :=
  let z := Sort.select q t a src names out w b
  let p := start ⟨a,z.1,out,w⟩ (.idSlot 0)
  let u := Sort.combine w p p dst z.2.1 0 z.2.2.1
  ⟨z.2.1,u.1,z.2.2.2+u.2⟩

def localCost (w a v m : ℕ) := Sort.fee w a v m + a*(3*w) + w*meter a m + a*(3*w)

set_option maxHeartbeats 900000 in
theorem relocate_spec [Fact q.Prime] (hd : xs.Nodup) (hn : simple N xs)
    (hq : q ≤ 2^w) (hw : t.2*xs.length ≤ 2^w)
    (hp : Packed src w b (Emit.serial N xs)) (hx : Packed names w b xs)
    (hs : src+w*(Emit.serial N xs).length ≤ out) (hi : names+w*xs.length ≤ out)
    (he : dst+w*xs.length ≤ out) (hr : Sort.high (layout N t xs out w) ≤ top)
    (ht : top ≤ b.size) :
    let ys := keep q N t xs
    let z := relocate q t xs.length src names dst out w b
    z.count = ys.length ∧ Packed dst w z.bank ys ∧ Window dst top b z.bank ∧
      z.probes ≤ localCost w xs.length (volume N xs) (keys N t xs).length := by
  intro ys
  let l := layout N t xs out w
  obtain ⟨heq,hb,hu,hc⟩ := Sort.place_spec hw hp hx hs hi (hr.trans ht)
  obtain ⟨hv,ho,_,_,hf,hz⟩ := run_spec hd hn hq hb
  rw [batch_eq hd hn] at hv ho
  have hw' := hu.trans (hz.widen le_rfl (le_max_right ..))
  have hy := names_packed (l := l) ho
  have ha := keep_le q N t xs
  have h₁ : dst+w*ys.length ≤ out := (Nat.add_le_add_left (Nat.mul_le_mul_left w ha) dst).trans he
  have h₂ : out ≤ top := le_trans (show out ≤ Sort.endSort out w l.m from
    (Nat.le_add_right ..).trans (Nat.le_add_right ..)) ((le_max_left ..).trans hr)
  have h₃ : out ≤ start l (.idSlot 0) := Nat.le_add_right ..
  obtain ⟨wu,pu,cu⟩ := Sort.copy_spec hy (dst := dst)
    (h₁.trans (h₂.trans (ht.trans_eq hw'.size.symm))) (.inr (h₁.trans h₃))
  unfold layout at hv
  simp only [relocate,Sort.select,heq,hv]
  exact ⟨rfl,pu,(hw'.widen ((Nat.le_add_right ..).trans he) hr).trans
    (wu.widen le_rfl (h₁.trans h₂)),
    Nat.add_le_add (Nat.add_le_add hc hf) (cu.trans (Nat.mul_le_mul_right _ ha))⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
