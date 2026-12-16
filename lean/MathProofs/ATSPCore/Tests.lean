import MathProofs.ATSPCore.Arithmetic

/-! Gate counts for the two off-diagonal obstruction tests.
Unavailable ports matter only through the two independent masks. -/
namespace ATSPCore.Circuit
open scoped Classical
variable {X V I : Type} {G : Bank X} {b : ℕ}

/-- Wire budget for one signed sum comparison. -/
def cmpCost (b : ℕ) :=
  let n := b+3
  addCost n (addCost n (addCost n 0 0) 1) 1 + 1

structure TableBits (G : Bank X) (b : ℕ) (f : X → ℤ) : Prop where
  bound : ∀ x, fits (f x) b
  read : ∀ i ≤ b, (fun x => digit (f x) i) ∈ G

lemma TableBits.compare {a c d : X → ℤ} (ha : TableBits G b a)
    (hc : TableBits G b c) (hd : TableBits G b d) :
    Has G (cmpCost b) (fun x => a x + c x < d x) ∧
    Has G (cmpCost b) (fun x => d x < a x + c x) := by
  let n := b+3
  have f := read_signed (n := n) ha.bound ha.read
  have g := read_signed (n := n) hc.bound hc.read
  have h := read_signed (n := n) hd.bound hd.read
  have z := (f.add g).add h.inv
  have one : WordBits G 1 n (fun _ => 1) := fun i _ => Has.lit _ _
  have lo (x : X) : fits (a x + c x + (-1 - d x) + 1) (b+2) ∧
      fits (a x + c x + (-1 - d x)) (b+2) := by
    have p := ha.bound x
    have q := hc.bound x
    have r := hd.bound x
    unfold fits at *
    rw [pow_add]
    norm_num
    omega
  constructor
  · have test := (z.add one).negative (w := b+2) (fun x => (lo x).1)
    exact ((test.mono (Nat.le_succ _))).convert (by intro x; omega)
  have test := (z.negative (w := b+2) (fun x => (lo x).2)).neg
  exact (test.convert (q := fun x => d x < a x + c x) (by intro x; omega)).mono (by
    change _ ≤ addCost n (addCost n (addCost n 0 0) 1) 1 + 1
    simp only [addCost,zero_add]
    omega)

structure Inputs (G : Bank X) (b : ℕ) (N : X → Network V I) (w : X → V → V → ℤ) : Prop where
  price : ∀ u v, TableBits G b (fun x => w x u v)
  row : ∀ u i, TableBits G b (fun x => (N x).F u i)
  col : ∀ i v, TableBits G b (fun x => (N x).K i v)
  emit : ∀ u i, (fun x => (N x).emit u i) ∈ G
  accept : ∀ i v, (fun x => (N x).accept i v) ∈ G

def testCost (a b : ℕ) := a*(cmpCost b + 4)+4

variable [Fintype I] {N : X → Network V I} {w : X → V → V → ℤ}

lemma Inputs.high (j : Inputs G b N w) (u v : V) :
    Has G (testCost (Fintype.card I) b) (fun x => (N x).high (w x) u v) := by
  have edge (i : I) := (Has.input (j.emit u i)).bin ((Has.input (j.accept i v)).bin
    ((j.row u i).compare (j.col i v) (j.price u v)).1 And) And
  have a := (Has.lit G (u ≠ v)).bin (any _ edge) And
  apply a.mono
  unfold testCost
  simp only [zero_add]
  nlinarith

lemma Inputs.low (j : Inputs G b N w) (u v : V) :
    Has G (testCost (Fintype.card I) b) (fun x => (N x).low (w x) u v) := by
  have edge (i : I) := (Has.input (j.emit u i)).bin ((Has.input (j.accept i v)).bin
    ((j.row u i).compare (j.col i v) (j.price u v)).2 (fun p q => p → q)) (fun p q => p → q)
  have a := (Has.lit G (u ≠ v)).bin (every _ edge) And
  apply a.mono
  unfold testCost
  simp only [zero_add]
  nlinarith

end ATSPCore.Circuit
