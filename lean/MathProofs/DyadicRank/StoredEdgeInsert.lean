import MathProofs.DyadicRank.StoredEdgeSlots

/-! Read a head, place a record below the suffix, then replace that
head. The new record can overlap either word of the consumed pair.
The row number costs a rectangular word product. -/
noncomputable section
namespace DyadicRank.StoredEdge
open Batch (bits lt_two_pow)
open StoredHit (port)
open StoredTrie (stride fee buildRate place place_spec push push_spec)
open StoredLinked (firstCell)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window load fetch fetch_probes)
variable {A n w p : ℕ} {m : Bank} {f : Lists n}

def insertFee (A w : ℕ) := A + 2*A*w + port A A + buildRate A + fee A A

def insert (A w x y r : ℕ) (m : Bank) :=
  let b := back A r (stride A)
  let i := Wide.multiply A A w x
  let h := fetch A i.1 m
  let u := place A y h.1.val 0 b.1.val m
  let z := push A A b.1.val i.1 u.mem
  (z.1,b.1.val,b.2+i.2+port A h.2+u.fee+z.2.2)

set_option maxHeartbeats 800000 in
theorem insert_spec (a : Item n) (h : Slots A (p+stride A) m f)
    (hn : n < 2^w) (hw : w ≤ A) (hb : firstCell A n ≤ p)
    (hm : p+stride A ≤ m.size) (ha : p+stride A < 2^A) :
    let z := insert A w a.1.val a.2.val (p+stride A) m
    Slots A p z.1 (prepend f a) ∧ z.2.1 = p ∧ z.2.2 = insertFee A w ∧
      Window p (p+stride A) m (place A a.2.val (load A (a.1.val*A) m).val 0 p m).mem ∧
      Window 0 ((n+1)*A) (place A a.2.val (load A (a.1.val*A) m).val 0 p m).mem z.1 := by
  have hi := head_bound (Nat.le_of_lt_succ a.1.isLt) A
  have hp : 0 < p := (Nat.add_pos_left Nat.zero_lt_one _).trans_le hb
  have hs : (n+1)*A ≤ p := (Nat.le_add_left _ _).trans hb
  have hx := (Nat.le_of_lt_succ a.1.isLt).trans_lt hn
  have hy := (a.2.isLt.trans hn).trans_le (Nat.pow_le_pow_right (by decide) hw)
  have ht := Wide.multiply_spec A A w a.1.val Nat.lt_two_pow_self hx
    (by rw [Nat.mul_comm]; omega)
  rw [Nat.mul_comm A a.1.val] at ht
  obtain ⟨hu,hv⟩ := Prod.mk.inj (back_eq ha)
  obtain ⟨_,hc,he,hf⟩ := place_spec hy (load A (a.1.val*A) m).isLt
    (by decide : 0 < 2^1) hp hm ha
  obtain ⟨_,hg,hz,hj⟩ := push_spec (by omega : p < 2^A)
    ((by omega : a.1.val*A+A ≤ m.size).trans_eq he.size.symm)
    (by omega : a.1.val*A+A < 2^A)
  simp only [load] at hf hj
  simp only [insert,hu,hv,ht,fetch_probes,load,hf,hj]
  exact ⟨change_head a h hb he hc hg hz,by trivial,rfl,he,hg.widen (Nat.zero_le _) hi⟩

end DyadicRank.StoredEdge
