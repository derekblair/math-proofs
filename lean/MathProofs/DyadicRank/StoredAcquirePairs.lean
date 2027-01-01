import MathProofs.DyadicRank.StoredAcquireFrame

/-! Read the payload from its high end. Both coordinates pass the
range and loop tests before either can enter the linked-cell writer.
Track the number of order records in a separate word. -/
noncomputable section
namespace DyadicRank.StoredAcquire
open StoredEdge (Item Lists prepend)
open TileController (below below_spec)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank load)
variable {A n w : ℕ} {as : List (Item n)} {f : Lists n}

def stop (v w k : ℕ) := v+k*(w+w)

theorem stop_succ (v w k : ℕ) : stop v w (k+1) = stop v w k+w+w := by
  unfold stop
  rw [Nat.succ_mul]
  omega

def Tape (v w : ℕ) (u : Bank) : List (Item n) → Prop
  | [] => True
  | a::xs =>
    (load w (stop v w xs.length) u).val = a.1.val ∧
    (load w (stop v w xs.length+w) u).val = a.2.val ∧
    a.1.val ≠ a.2.val ∧ Tape v w u xs

theorem grows (as : List (Item n)) (f : Lists n) :
    (f n).length ≤ (as.foldl prepend f n).length := by
  induction as generalizing f with
  | nil => exact le_rfl
  | cons a as ih =>
    refine le_trans ?_ (ih (prepend f a))
    by_cases h : n = a.1.val <;> simp [prepend,h]

def gate (A w n x y c : ℕ) :=
  let a := below w n x
  let b := below w y n
  let l := below w x y
  let r := below w y x
  let t := below w x n
  let z := Bits.adc A c 0 (if t.1 then 0 else 1)
  (!a.1 && b.1 && (l.1 || r.1),z.1,a.2+b.2+l.2+r.2+t.2+z.2+8)

def testFee (A w : ℕ) := 5*w+A+8

theorem gate_spec {x y c : ℕ} (hn : n < 2^w) (hx : x < 2^w) (hy : y < 2^w)
    (hc : c < 2^A) :
    let z := gate A w n x y c
    (z.1 = true ↔ x ≤ n ∧ y < n ∧ x ≠ y) ∧
    z.2.1 = c+(if x < n then 0 else 1) ∧ z.2.2 = testFee A w := by
  have ht := Bits.adc_spec A c 0 (if x < n then 0 else 1) hc (Nat.two_pow_pos A)
    (by split <;> decide)
  simp only [gate,below_spec _ _ _ hn hx,below_spec _ _ _ hy hn,
    below_spec _ _ _ hx hy,below_spec _ _ _ hy hx,below_spec _ _ _ hx hn,
    Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    decide_eq_true_eq,ht,Nat.add_zero]
  exact ⟨by omega,trivial,by unfold testFee; omega⟩

theorem gate_ok (a : Item n) (hn : n < 2^w) (ha : n < 2^A)
    (hc : (f n).length ≤ n) (hd : a.1.val ≠ a.2.val) :
    gate A w n a.1.val a.2.val (f n).length =
      (true,(prepend f a n).length,testFee A w) := by
  have hx := Nat.le_of_lt_succ a.1.isLt
  obtain ⟨hh,hz,hp⟩ := gate_spec hn (hx.trans_lt hn) (a.2.isLt.trans hn) (hc.trans_lt ha)
  refine Prod.ext (hh.mpr ⟨hx,a.2.isLt,hd⟩) (Prod.ext (hz.trans ?_) hp)
  by_cases h : n = a.1.val
  · simp only [prepend,ite_eq_left h,ite_eq_right (by omega : ¬ a.1.val < n),List.length_cons]
  · simp only [prepend,ite_eq_right h,ite_eq_left (by omega : a.1.val < n),Nat.add_zero]

def finish (A n c : ℕ) :=
  let l := below A n c
  let r := below A c n
  (!(l.1 || r.1),l.2+r.2+3)

theorem finish_spec {c : ℕ} (hn : n < 2^A) (hc : c < 2^A) :
    finish A n c = (decide (c = n),A+A+3) := by
  rw [finish,below_spec _ _ _ hn hc,below_spec _ _ _ hc hn]
  rcases lt_trichotomy c n with h|h|h
  · simp [h,h.ne]
  · simp [h]
  · simp [h,h.ne']

end DyadicRank.StoredAcquire
