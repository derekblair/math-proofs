import MathProofs.DyadicRank.DeferredBlock
import MathProofs.DyadicRank.PanelOpen

/-! Project the count rectangle directly at the output prime. In
particular the list for reconstruction of an integer numerator and
the per-entry CRT are absent from this opening. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred
open Arena Route Sparse Hier Finset
variable {n p b q : ℕ} {h : Heap n} {N : Input n} {xs ys : List (Fin n)}

/-- The two reductions read the selected square and the full rectangle. -/
def feedAt (b q : ℕ) (a : Block xs) :=
  let k := bits (limit (Fin n))
  let M := decode (rowOrder xs) (winnerOrder a.z) a.counts
  let G := restrictRows (keys a.z.ids) M
  Bits.uniformStep b q (Bits.blockWords b k q G) (Bits.feedBlock b k q M)

def feedFee (b k x s : ℕ) := Bits.squareFeed s b k + x*Bits.rowFeed s b k

def feedRate (b k r : ℕ) :=
  r*(4*(b+1)*k) + 22*(r*r)*Bits.perCube b k + Bits.rowFeed r b k

/-- Spend one dimension of the cube on the source cardinality. The
zero test costs b even on an empty square. -/
theorem feedFee_le (b k x s r : ℕ) (hx : s ≤ x) (hr : s ≤ r) :
    feedFee b k x s ≤ b + x*feedRate b k r := by
  have hd : s^3 ≤ x*(r*r) := by
    rw [show s^3 = s*(s*s) by ring]
    exact Nat.mul_le_mul hx (Nat.mul_le_mul hr hr)
  have ha : Bits.rowFeed s b k ≤ Bits.rowFeed r b k :=
    Nat.add_le_add (Nat.mul_le_mul_right _ hr)
      (Nat.mul_le_mul hr (Nat.mul_le_mul_right _ hr))
  have hs : Bits.squareFeed s b k ≤
      x*r*(4*(b+1)*k) + (b+22*(x*(r*r))*Bits.perCube b k) :=
    Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hr))
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 22 hd)) _)
  exact (Nat.add_le_add hs (Nat.mul_le_mul_left x ha)).trans_eq (by unfold feedRate; ring)

variable [hq : Fact q.Prime]

/-- Equality of canonical natural words is needed for the scaling product. -/
theorem feedAt_spec (hb : q ≤ 2^b) (t : Index h p (panel N xs ys).1) (a : Panel xs) :
    let R := support N xs.toFinset ys.toFinset
    let s := keys a.z.ids
    let u := feedAt b q (retainCounts h p xs a)
    (∀ i j, u.1 i j = (numerator R s i j : ZMod q).val) ∧
      u.2 ≤ feedFee b (bits (limit (Fin n))) xs.toFinset.card s.card := by
  let R := support N xs.toFinset ys.toFinset
  let s := keys a.z.ids
  let k := bits (limit (Fin n))
  have he : feedAt b q (retainCounts h p xs a) = Bits.uniformFeed b k q R s := by
    simp only [feedAt,retainCounts,rectangleWords_eq t,Bits.uniformFeed,dite_eq_left hq.out]
    rfl
  dsimp only
  rw [he]
  constructor
  · intro i j
    have hg := (Bits.gramWords_spec b k hq.out hb R s (Bits.gram_lt R s)).1
    have ha := (Bits.uniformAdjW_spec b k hb (Gram.reduce q (gram R s))).1
    have hm := Bits.feed_val b k q hq.out hb R s (Gram.reduce q (gram R s)).adjugate
      (Bits.cross_lt R s)
    simp only [Bits.uniformFeed,dite_eq_left hq.out,Bits.uniformStep,hg,ha,hm]
    exact congrArg ZMod.val (Bits.reduce_numerator q R s i j)
  · have hc := (Bits.uniformFeed_spec b q hq.out hb R s).2
    rw [Fintype.card_coe] at hc
    exact hc

/-- Read the numerator word and the reciprocal, write the scaled word. -/
def scaleAt (b q α inv x : ℕ) :=
  let z := Bits.times b q x b inv
  ((z.1 : ZMod q),z.2+3*transfer α b)

def scaleFee (b α : ℕ) := Bits.productCost b + 3*transfer α b

theorem scaleAt_spec (hb : q ≤ 2^b) (α : ℕ) (D X : ℤ) :
    scaleAt b q α ((D : ZMod q)⁻¹).val (X : ZMod q).val =
      ((X : ZMod q)/D,scaleFee b α) := by
  simp only [scaleAt,Bits.times_spec b hb,ZMod.natCast_zmod_val,div_eq_mul_inv,
    scaleFee,Bits.productCost]

def openBlock (b q w α : ℕ) [Fact q.Prime] (h : Heap n) (p : ℕ)
    (xs ys : List (Fin n)) (a : Block xs) : Strip (Fin n) (ZMod q) × ℕ :=
  let s := keys a.z.ids
  let inv := inverseWord b (spanBits n s.card+1) q Fact.out (readInt a.divisor)
  let m := feedAt b q a
  let l := fun i j => scaleAt b q α inv.1 (m.1 i j)
  let u := fun (j : s) y => wordProbe h p j.val.val y
  let cols := (univ : Finset s).toList.map fun j =>
    (fun x => if hx : x ∈ xs.toFinset then (l ⟨x,hx⟩ j).1 else 0,
     fun y => ((u j y).1 : ZMod q))
  let reads := (s.card*s.card + xs.toFinset.card*s.card)*transfer α (bits (limit (Fin n)))
  (cols,m.2 + reads + (inv.2+transfer α (spanBits n s.card+1)) +
    s.card*transfer α (height n) + (∑ i : xs.toFinset, ∑ j : s, (l i j).2) +
    ∑ j, ∑ y ∈ ys.toFinset, ((u j y).2*traffic w + transfer α b))

def blockFee (n b w α x y s : ℕ) :=
  let k := bits (limit (Fin n))
  feedFee b k x s + (s*s+x*s)*transfer α k + openFixed n b α s +
    s*transfer α (height n) + x*(s*scaleFee b α) + s*(y*binaryFee n b w α)

private theorem scaleAt_cost (b q α inv x : ℕ) :
    (scaleAt b q α inv x).2 = scaleFee b α := by
  simp only [scaleAt,Bits.times_cost,scaleFee,Bits.productCost]

/-- Count both sums on the selected columns of the block itself, before
specializing the block to the output of the selection algorithm. -/
private theorem openBlock_cost (hb : q ≤ 2^b) (w α : ℕ) (h : Heap n) (p : ℕ)
    (xs ys : List (Fin n)) (a : Block xs) (hg : q.Coprime (readInt a.divisor).natAbs)
    (hc : (feedAt b q a).2 ≤
      feedFee b (bits (limit (Fin n))) xs.toFinset.card (keys a.z.ids).card) :
    (openBlock b q w α h p xs ys a).2 ≤
      blockFee n b w α xs.toFinset.card ys.toFinset.card (keys a.z.ids).card := by
  have hi := inverseWord_spec b _ q hb _ (readInt_fits a.divisor) (int_cast_ne_zero hq.out hg)
  simp only [openBlock,hi,scaleAt_cost,wordProbe_spec,sum_const,card_univ,
    Fintype.card_coe,Nat.nsmul_eq_mul,blockFee,openFixed,reciprocalFee,binaryFee]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right hc _) _) _) _) _

set_option maxHeartbeats 800000 in
theorem openBlock_spec (hb : q ≤ 2^b) (w α : ℕ) (t : Index h p (panel N xs ys).1)
    (hg : q.Coprime (readInt (chosenRun 0 h p xs).1.divisor).natAbs) :
    let a := (chosenRun 0 h p xs).1
    let u := openBlock b q w α h p xs ys (reference h p xs)
    u.1 = reopen (ZMod q) h p xs a ∧
      u.2 ≤ blockFee n b w α xs.toFinset.card ys.toFinset.card (keys a.z.ids).card := by
  let a := (chosenRun 0 h p xs).1
  have hi := inverseWord_spec b _ q hb _ (readInt_fits a.divisor) (int_cast_ne_zero hq.out hg)
  obtain ⟨hv,hc⟩ := feedAt_spec hb t a
  have hm : readBoard xs a.z a.coeffs =
      numerator (support N xs.toFinset ys.toFinset) (keys a.z.ids) :=
    (chosenRun_read 0 t).2.2.trans (table_eq _ _)
  dsimp only [retainCounts] at hv
  change (openBlock b q w α h p xs ys (retainCounts h p xs a)).1 = reopen (ZMod q) h p xs a ∧
    (openBlock b q w α h p xs ys (retainCounts h p xs a)).2 ≤
      blockFee n b w α xs.toFinset.card ys.toFinset.card (keys a.z.ids).card
  constructor
  · simp only [openBlock,retainCounts,hi,hv,scaleAt_spec hb,wordProbe_spec,
      reopen,hm,render,indicator]
    rfl
  · exact openBlock_cost hb w α h p xs ys (retainCounts h p xs a) hg hc

end DyadicRank.Cache.Slots.Deferred
