import MathProofs.DyadicRank.RankSetup
import MathProofs.DyadicRank.WordSum
import MathProofs.DyadicRank.Screen

/-! A rank-48 product with a blocked summation index. The auxiliary
prime and coefficient table are shared across all sides up to n. -/
noncomputable section
namespace DyadicRank.MomentGrid
open Matrix SevenProduct SevenWords TileGrid

def bits (n b : ℕ) := max b (Nat.clog 2 (searchLimit (n+18)))

def setup (n B : ℕ) :=
  let N := searchLimit (n+18)
  PrimeTable.searchColumns N + (N+1)*(B+1) + Rank48.setupCost B

theorem setup_le (n B : ℕ) :
    let N := searchLimit (n+18)
    (PrimeTable.enumerate N).2 + (N+1)*(B+1) + Rank48.setupCost B ≤ setup n B :=
  Nat.add_le_add_right (Nat.add_le_add_right (PrimeTable.enumerate_eq _).2 _) _

def square (n B q : ℕ) {d : ℕ} (A C : Sq ℕ d) :=
  if q = 2 then
    let p := Rank48.auxiliary n
    Rank48.binary B p (Rank48.generate B p) A C
  else Rank48.square B q (Rank48.generate B q) A C

variable {n B q d : ℕ}

private theorem sixteen [Fact q.Prime] (h : q ≠ 2) : (16 : ZMod q) ≠ 0 := by
  have ht : (2 : ZMod q) ≠ 0 := by
    have hx : ((2 : ℕ) : ZMod q).val = 2 := by
      have := (Fact.out : q.Prime).two_le
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    norm_num at hx
    intro he
    rw [he,ZMod.val_zero] at hx
    contradiction
  rw [show (16 : ZMod q) = 2^4 by norm_num]
  exact pow_ne_zero _ ht

/-- Use the low bit *before* adding to the binary accumulator. -/
theorem square_ok [Fact q.Prime] (hq : q ≤ 2^B) (hl : searchLimit (n+18) ≤ 2^B)
    (hd : d ≤ n) (A C : Sq (ZMod q) d) :
    square n B q (words A) (words C) = words (A*C) := by
  unfold square
  split
  next h =>
    subst q
    obtain ⟨hp,hs,hu⟩ := Rank48.auxiliary_spec n
    let : Fact (Rank48.auxiliary n).Prime := ⟨hp⟩
    have hn := sixteen (q := Rank48.auxiliary n) (by omega)
    simp only [Rank48.generate_eq (hu.trans hl) hn]
    exact Rank48.binary_ok (hu.trans hl) hn (by omega) A C
  next h =>
    rw [Rank48.generate_eq hq (sixteen h)]
    exact Rank48.square_ok hq (sixteen h) A C

variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D]

abbrev Slots (I : Type) [Fintype I] (d : ℕ) := Fin (count (Fintype.card I) d) × Fin d

def slot (hd : 0 < d) (i : I) : Slots I d :=
  let x := Fintype.equivFin I i
  (block hd x,lane hd x)

theorem slot_injective (hd : 0 < d) : Function.Injective (slot (I := I) hd) := by
  intro i j h
  have hI := Nat.zero_lt_of_lt (Fintype.equivFin I i).isLt
  have e := congrArg (fun z : Slots I d => index hI z.1 z.2) h
  simp only [slot,index_block hI hd] at e
  exact (Fintype.equivFin I).injective e

/-- A missing lane contributes zero, including on the contracted axis. -/
def fill {K : Type} [Zero K] (hd : 0 < d) (f : I → K) (z : Slots I d) : K := by
  classical
  exact if h : z ∈ Set.range (slot (I := I) hd) then f (Classical.choose h) else 0

theorem fill_slot {K : Type} [Zero K] (hd : 0 < d) (f : I → K) (i : I) :
    fill hd f (slot hd i) = f i := by
  have h : slot hd i ∈ Set.range (slot (I := I) hd) := ⟨i,rfl⟩
  rw [fill,dite_eq_left h,(slot_injective (I := I) hd) (Classical.choose_spec h)]

def pad (hd : 0 < d) (A : I → J → ZMod q) (i : Slots I d) (j : Slots J d) : ZMod q :=
  fill hd (fun x => fill hd (A x) j) i

theorem padded_dot (hd : 0 < d) (A : I → D → ZMod q) (C : D → J → ZMod q)
    (i : I) (j : J) :
    (∑ z : Slots D d, pad hd A (slot hd i) z * pad hd C z (slot hd j)) =
      ∑ k, A i k * C k j := by
  symm
  apply Fintype.sum_of_injective (slot (I := D) hd) (slot_injective hd)
  · intro z hz
    rw [pad,fill_slot,fill,dite_eq_right hz,zero_mul]
  · intro k
    simp only [pad,fill_slot]

def piece (hd : 0 < d) (A : I → J → ZMod q)
    (a : Fin (count (Fintype.card I) d)) (c : Fin (count (Fintype.card J) d)) :
    Sq (ZMod q) d :=
  of fun x y => pad hd A (a,x) (c,y)

/-- All lanes of each square are shared. Only the accumulation columns
are returned per lane. The square itself is charged once in 'columns'. -/
def laneSum (n B : ℕ) (hd : 0 < d) (A : I → D → ZMod q) (C : D → J → ZMod q)
    (i : I) (j : J) :=
  let x := slot hd i
  let y := slot hd j
  WordSieve.collect B q (List.ofFn fun k : Fin (count (Fintype.card D) d) =>
    (square n B q (words (piece hd A x.1 k)) (words (piece hd C k y.1)) x.2 y.2,0))

theorem laneSum_spec [Fact q.Prime] (hq : q ≤ 2^B) (hl : searchLimit (n+18) ≤ 2^B)
    (hd : 0 < d) (hn : d ≤ n) (A : I → D → ZMod q) (C : D → J → ZMod q) (i : I) (j : J) :
    laneSum n B hd A C i j =
      ((∑ k, A i k * C k j).val,count (Fintype.card D) d * (2*(B+1))) := by
  let x := slot hd i
  let y := slot hd j
  let m := count (Fintype.card D) d
  let f := fun k : Fin m => (piece hd A x.1 k * piece hd C k y.1) x.2 y.2
  let g := fun k : Fin m => ((f k).val,0)
  have e : (∑ k, f k) = ∑ k, A i k * C k j := by
    rw [← padded_dot hd A C i j,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl ?_
    intro k _
    exact Matrix.mul_apply (M := piece hd A x.1 k) (N := piece hd C k y.1) (i := x.2) (k := y.2)
  have h := WordSieve.collect_spec B hq f 0 g (fun _ => rfl) (List.ofFn id)
  simp only [List.map_ofFn,Function.comp_id,List.length_ofFn,Fin.sum_ofFn,e,
    zero_add,WordSieve.addCost] at h
  simp only [laneSum,square_ok hq hl hn]
  exact h

def product (n B d : ℕ) (A : I → D → ZMod q) (C : D → J → ZMod q) (i : I) (j : J) : ZMod q :=
  if hd : 0 < d then ((laneSum n B hd A C i j).1 : ZMod q) else 0

theorem product_ok [Fact q.Prime] (hq : q ≤ 2^B) (hl : searchLimit (n+18) ≤ 2^B)
    (hd : 0 < d) (hn : d ≤ n) (A : I → D → ZMod q) (C : D → J → ZMod q) (i : I) (j : J) :
    product n B d A C i j = ∑ k, A i k * C k j := by
  simp only [product,dite_eq_left hd,laneSum_spec hq hl hd hn A C i j,ZMod.natCast_zmod_val]

/-- One square and a complete tile of additions per triple of blocks. -/
def columns (B d x k y : ℕ) :=
  count x d * count k d * count y d *
    (Rank48.budget B (Nat.clog 4 d) + d^2*(2*(B+1)))

def grid (B a c d : ℕ) := gridColumns a c d B (Rank48.budget B (Nat.clog 4 d))

theorem count_mono (d : ℕ) : Monotone (fun a => count a d) := by
  intro x y h
  unfold count
  exact Nat.div_le_div_right (by omega)

theorem single (hd : 0 < d) {x : ℕ} (hx : x ≤ d) : count x d ≤ 1 := by
  rw [count,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hd]
  omega

theorem columns_le {x k y a c : ℕ}
    (h : count x d * count k d * count y d ≤ count a d * count c d) :
    columns B d x k y ≤ grid B a c d := Nat.mul_le_mul_right _ h

end DyadicRank.MomentGrid
