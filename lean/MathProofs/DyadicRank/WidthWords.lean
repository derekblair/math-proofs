import MathProofs.DyadicRank.TileLengths

/-! Arithmetic for deriving the controller width. Bit lengths and concatenation
of length fields are wiring, as in the size-driven tile controller. -/
namespace DyadicRank.TileController

def header (n R p : ℕ) := n.size.size + (R.size.size + p.size)

def reserve (n R p : ℕ) :=
  let k := header n R p
  let t := halves k p
  let z := Wide.multiply k R.size p.size t.1.2
  let g := below k n.size z.1
  ((if g.1 then z.1 else n.size),t.1.1,t.1.2,t.2+z.2+g.2)

theorem reserve_eq (n R p : ℕ) :
    let k := header n R p
    reserve n R p = (width n R p,p/2,p-p/2,k+2*k*p.size+k) := by
  let k := header n R p
  have hk : R.size.size + p.size ≤ k := Nat.le_add_left _ _
  have hn : n.size < 2^k := Nat.size_le.mp (Nat.le_add_right _ _)
  have hr : R.size < 2^k := Nat.size_le.mp (by omega)
  have hp : p < 2^k := Nat.size_le.mp (by omega)
  have ht : p-p/2 < 2^p.size := (Nat.sub_le _ _).trans_lt (Nat.lt_size_self p)
  have hz : R.size * (p-p/2) < 2^k := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) ht
  simp only [reserve,halves_spec (header n R p) p hp,Wide.multiply_spec (header n R p) _ _ _ hr ht hz,
    below_spec (header n R p) _ _ hn hz,decide_eq_true_eq,width]
  split
  next h => rw [max_eq_right h.le]
  next h => rw [max_eq_left (le_of_not_gt h)]

def compileWords {V : Type} (R p d : ℕ) (xs : List V) : Plan × ℕ :=
  let a := measure xs
  let r := reserve a.1 R p
  let u := power r.1 R r.2.1
  let t := power r.1 R r.2.2.1
  let z := build r.1 R u.1 t.1 d a.1
  (z.1,a.2 + (u.2 + t.2) + z.2 + r.2.2.2)

theorem compileWords_spec {V : Type} (R p d : ℕ) (xs : List V) (w : ℝ)
    (hr : 1 ≤ R) (hp : 2 ≤ p) :
    let n := xs.length
    let b := width n R p
    let k := header n R p
    let z := compileWords R p d xs
    z.1.cost w = treeTiles R p w d xs ∧
    z.2 ≤ n*n.size + p*(2*b*b) + (b + (n-1)*(5*b)) + (k+2*k*p.size+k) := by
  have h := compile_spec R p d xs w hr hp
  simp only [compileWords,reserve_eq]
  refine ⟨h.1,Nat.add_le_add h.2 ?_⟩
  rw [(measure_spec xs).1]

/-- Count a canonical little-endian bit list, using the same ripple
increments as for the original vertex list. -/
def lengthRun (x : ℕ) := measure x.bits

theorem lengthRun_spec (x : ℕ) :
    (lengthRun x).1 = x.size ∧ (lengthRun x).2 ≤ x.size*x.size.size := by
  simpa only [lengthRun,Nat.size_eq_bits_len] using measure_spec x.bits

def readWidths (n R p : ℕ) :=
  let a := lengthRun n
  let c := lengthRun R
  let f := lengthRun p
  let x := lengthRun a.1
  let y := lengthRun c.1
  let k := x.1 + (y.1 + f.1)
  let t := halves k p
  let z := Wide.multiply k c.1 f.1 t.1.2
  let g := below k a.1 z.1
  (((if g.1 then z.1 else a.1),t.1.1,t.1.2,t.2+z.2+g.2),
    a.2+c.2+f.2+x.2+y.2)

def lengthPrice (x : ℕ) := x.size*x.size.size

def extraction (n R p : ℕ) :=
  lengthPrice n + lengthPrice R + lengthPrice p + lengthPrice n.size + lengthPrice R.size

theorem readWidths_spec (n R p : ℕ) :
    (readWidths n R p).1 = reserve n R p ∧ (readWidths n R p).2 ≤ extraction n R p := by
  simp only [readWidths,(lengthRun_spec _).1]
  refine ⟨rfl,?_⟩
  unfold extraction lengthPrice
  gcongr <;> exact (lengthRun_spec _).2

def compileBits {V : Type} (R p d : ℕ) (xs : List V) : Plan × ℕ :=
  let a := measure xs
  let s := readWidths a.1 R p
  let r := s.1
  let u := power r.1 R r.2.1
  let t := power r.1 R r.2.2.1
  let z := build r.1 R u.1 t.1 d a.1
  (z.1,a.2 + (u.2 + t.2) + z.2 + r.2.2.2 + s.2)

theorem compileBits_spec {V : Type} (R p d : ℕ) (xs : List V) (w : ℝ)
    (hr : 1 ≤ R) (hp : 2 ≤ p) :
    let n := xs.length
    let b := width n R p
    let k := header n R p
    let z := compileBits R p d xs
    z.1.cost w = treeTiles R p w d xs ∧
    z.2 ≤ n*n.size + p*(2*b*b) + (b + (n-1)*(5*b)) + (k+2*k*p.size+k) +
      extraction n R p := by
  have h := compileWords_spec R p d xs w hr hp
  simp only [compileBits,(readWidths_spec _ _ _).1]
  refine ⟨h.1,Nat.add_le_add h.2 ?_⟩
  rw [(measure_spec xs).1]
  exact (readWidths_spec _ _ _).2

end DyadicRank.TileController
