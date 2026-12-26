import MathProofs.DyadicRank.ProjectionRate

/-! Open one directed slice without constructing an intermediate array
of counts or loading its signed divisor. The reduced rectangle is shared
between the restricted Gram view and the rectangular grid. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier Finset
variable {n B q L p r start : ℕ} {xs ys : List (Fin n)} {h : Heap n} {N : Input n}

def side (n : ℕ) := 2^Nat.clog 2 n

def cellFee (n B α L : ℕ) :=
  let k := bits (limit (Fin n))
  L + transfer L k + 4*(B+1)*k + transfer α B

def sliceFee (n B w α L x y s : ℕ) :=
  calculation B α x s + 2*transfer α L + x*s*cellFee n B α L +
    s*transfer α (height n) + s*(y*binaryFee n B w α)

def constantFee (B α L : ℕ) := fixedWork B α + 2*transfer α L

def sourceFee (n B α L r : ℕ) :=
  rowWork B r * MomentGrid.factor B α + r*cellFee n B α L + transfer α (height n)

theorem sliceFee_le (w α L : ℕ) (hb : 1 ≤ B) (xs ys : List (Fin n))
    (s : ℕ) (hx : s ≤ xs.toFinset.card) (hr : s ≤ r) :
    sliceFee n B w α L xs.toFinset.card ys.toFinset.card s ≤
      constantFee B α L + xs.length*sourceFee n B α L r + ys.length*targetFee n B w α r := by
  have ha := xs.toFinset_card_le
  have hc := (calculation_rows B α _ _ _ hb hx hr).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) _)
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hc _)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hr))) (Nat.mul_le_mul_right _ (hx.trans ha)))
    (Nat.mul_le_mul hr (Nat.mul_le_mul_right _ ys.toFinset_card_le))).trans_eq ?_
  unfold constantFee sourceFee targetFee
  ring

def openSlice (B q w α : ℕ) [Fact q.Prime] (h : Heap n) (p : ℕ)
    (xs ys : List (Fin n)) (mem : Array (CellWord n)) (a : Slice L xs) :
    Strip (Fin n) (ZMod q) × ℕ :=
  let s := keys a.z.ids
  let z := project (side n) B q (bits (limit (Fin n))) s (viewCounts mem a)
  let cols := (univ : Finset s).toList.map fun j =>
    (fun x => if hx : x ∈ xs.toFinset then z ⟨x,hx⟩ j else 0,
     fun y => ((wordProbe h p j.val.val y).1 : ZMod q))
  (cols,sliceFee n B w α L xs.toFinset.card ys.toFinset.card s.card)

variable [hq : Fact q.Prime]

set_option maxHeartbeats 800000 in
theorem openSlice_spec (hb : q ≤ 2^B) (hl : searchLimit (side n+18) ≤ 2^B)
    (w α : ℕ) (t : Index h p (panel N xs ys).1)
    (hr : (cut (host N) xs.toFinset ys.toFinset).rank ≤ r)
    (hg : q.Coprime (readInt (chosenRun 0 h p xs).1.divisor).natAbs)
    {mem : Array (CellWord n)} (hs : Segment L mem start (reference h p xs).counts.toList) :
    let z := openSlice B q w α h p xs ys mem (locate L start (reference h p xs))
    z.1 = reopen (ZMod q) h p xs (chosenRun 0 h p xs).1 ∧
    z.2 ≤ constantFee B α L + xs.length*sourceFee n B α L r + ys.length*targetFee n B w α r := by
  let a := (chosenRun 0 h p xs).1
  let s := keys a.z.ids
  let R := support N xs.toFinset ys.toFinset
  have hx : s.card ≤ xs.toFinset.card := by
    simpa only [Fintype.card_coe] using card_le_univ s
  have hS : s.card ≤ side n := by
    have hn : xs.toFinset.card ≤ n := by simpa using card_le_univ xs.toFinset
    exact (hx.trans hn).trans (Nat.le_pow_clog (by decide) _)
  have hB : 1 ≤ B := by
    by_contra! he
    rw [show B = 0 by omega,pow_zero] at hb
    have := hq.out.two_le
    omega
  constructor
  · have hd : readInt a.divisor = (gram R s).det := (chosenRun_read 0 t).2.1
    have hm : readBoard xs a.z a.coeffs = numerator R s :=
      (chosenRun_read 0 t).2.2.trans (table_eq _ _)
    have hn : ((gram R s).det : ZMod q) ≠ 0 := by
      rw [← hd]
      exact int_cast_ne_zero hq.out hg
    have hv := viewCounts_eq (start := start) (L := L) (mem := mem) t a hs
    have he := project_ok hb hl R s hS hn
    dsimp only [s,R] at he hm hd
    change (openSlice B q w α h p xs ys mem (locate L start (retainCounts h p xs a))).1 =
      reopen (ZMod q) h p xs a
    dsimp only [openSlice]
    rw [hv]
    simp only [locate,retainCounts,he,reopen,hm,hd,render,wordProbe_spec,indicator]
  · exact sliceFee_le w α L hB xs ys s.card hx (chosen_rank t hr)

end DyadicRank.Cache.Slots.Deferred.Direct
