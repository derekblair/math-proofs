import MathProofs.DyadicRank.ProjectionRate

/-! Materialized rank-48 products. A batch builds one array of charged
results. Both the readers and the sum of charges use that array. The
coefficient bank is independent of the dimension of a square. -/
noncomputable section
namespace DyadicRank.Shared
open Matrix SevenProduct SevenWords
open Rank48 (Ix Tables Grid dot mix splitIndex budget auxiliary generate)

variable {n : ℕ} {α I J : Type}

/-- The auxiliary sum is an accounting field. The data projection of
each array cell is available by its original finite index. -/
def batch (f : Fin n → α × ℕ) : (Fin n → α) × ℕ :=
  let a := Array.ofFn f
  (fun i => (a[i.val]'(by simp [a])).1, (a.map Prod.snd).sum)

theorem batch_eq (f : Fin n → α) (c : ℕ) :
    batch (fun i => (f i,c)) = (f,n*c) := by
  apply Prod.ext
  · funext i
    simp [batch]
  · have e : (Array.ofFn fun _ : Fin n => c) = Array.replicate n c := by
      ext <;> simp
    simp only [batch,Array.map_ofFn,Function.comp_def,e,Array.sum_replicate_nat]

/-- A flat buffer behind a matrix view. All finite indexing maps are
still wiring, including the maps for the two kinds of quadrant index. -/
def hold [Fintype I] [Fintype J] (A : Matrix I J ℕ) : Matrix I J ℕ :=
  let e := (Fintype.equivFin I).symm
  let f := (Fintype.equivFin J).symm
  let a := Cache.pack e f A
  Cache.unpack e f 0 a

theorem hold_eq [Fintype I] [Fintype J] (A : Matrix I J ℕ) : hold A = A := by
  exact Cache.unpack_pack (Fintype.equivFin I).symm (Fintype.equivFin J).symm 0 A

structure Bank where
  L : Matrix (Fin 48) Ix ℕ
  R : Matrix (Fin 48) Ix ℕ
  P : Matrix (Fin 48) Ix ℕ

def bank (T : Tables) : Bank :=
  ⟨hold (of fun (r : Fin 48) a => T.L r.val a),hold (of fun (r : Fin 48) a => T.R r.val a),
   hold (of fun (r : Fin 48) a => T.P r.val a)⟩

/-- Only the 48 allocated rows can be read. -/
def entry (f : Fin 48 → ℕ) (r : ℕ) := if h : r < 48 then f ⟨r,h⟩ else 0

theorem dot48 (B p : ℕ) (c v : ℕ → ℕ) :
    dot B p (entry fun r => c r.val) (entry fun r => v r.val) (List.range 48) =
      dot B p c v (List.range 48) := by
  suffices ∀ l : List ℕ, (∀ i ∈ l, i < 48) →
      dot B p (entry fun r => c r.val) (entry fun r => v r.val) l = dot B p c v l from
    this _ (fun _ h => List.mem_range.mp h)
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons i l ih =>
    intro h
    have hi := h i (by simp)
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [dot,dot,ht]
    simp only [entry,dite_eq_left hi]

def finish (B p : ℕ) (T : Bank) (z : Fin 48 → Sq ℕ n) : Grid ℕ n :=
  hold (of fun (i j : Fin 4 × Fin n) => dot B p (entry fun r => T.P r (i.1,j.1))
    (entry fun r => z r i.2 j.2) (List.range 48))

theorem finish_eq (B p : ℕ) (T : Tables) (f : Sq ℕ n → Sq ℕ n → Sq ℕ n)
    (A C : Grid ℕ n) :
    finish B p (bank T) (fun r => f (mix B p ((bank T).L r) A) (mix B p ((bank T).R r) C)) =
      Rank48.step B p T f A C := by
  simp only [finish,bank,hold_eq]
  ext i j
  exact dot48 B p (fun r => T.P r (i.1,j.1))
    (fun r => f (mix B p (T.L r) A) (mix B p (T.R r) C) i.2 j.2)

/-- t is the price of one operand transfer. There are two input
mixes for each child and one 48-term dot per parent output cell. -/
def multiply (B p t : ℕ) (T : Bank) :
    (m : ℕ) → Sq ℕ (4^m) → Sq ℕ (4^m) → Sq ℕ (4^m) × ℕ
  | 0, A, C =>
    (hold (of fun _ _ => (Bits.times B p (A 0 0) B (C 0 0)).1),Bits.productCost B + 3*t)
  | m+1, A, C =>
    let e := splitIndex m
    let terms := price B + 6*t
    let z := batch fun r : Fin 48 =>
      let x := hold (mix B p (T.L r) (A.submatrix e e))
      let y := hold (mix B p (T.R r) (C.submatrix e e))
      let u := multiply B p t T m x y
      (u.1,u.2+2*16*(4^m)^2*terms)
    ((finish B p T z.1).submatrix e.symm e.symm,z.2 + 16*48*(4^m)^2*terms)

def squareCost (B t m : ℕ) := budget B m + MomentGrid.moves m * t

set_option maxHeartbeats 800000 in
theorem multiply_eq (B p t : ℕ) (T : Tables) (m : ℕ) (A C : Sq ℕ (4^m)) :
    multiply B p t (bank T) m A C = (Rank48.run B p T m A C,squareCost B t m) := by
  induction m with
  | zero => rw [multiply,hold_eq,Rank48.run,squareCost,budget,MomentGrid.moves]
  | succ m ih =>
    simp only [multiply,hold_eq,ih,batch_eq,finish_eq B p T (Rank48.run B p T m),Rank48.run]
    apply Prod.ext
    · rfl
    · dsimp only [squareCost]
      rw [budget,MomentGrid.moves]
      ring

/-- The cropped product is stored too. At two take the low bit on
the write back, before any further operation in the original field. -/
def crop (B p t : ℕ) (binaryMode : Bool) (T : Bank) (A C : Sq ℕ n) :=
  let m := Nat.clog 4 n
  let i := Fin.castLE (Nat.le_pow_clog (show 1 < 4 by decide) n)
  let z := multiply B p t T m (padded (4^m) A) (padded (4^m) C)
  let u := z.1.submatrix i i
  (hold (if binaryMode then u.map (fun x => x % 2) else u),z.2 + 2*n^2*t)

abbrev Engine := (d : ℕ) → Sq ℕ d → Sq ℕ d → Sq ℕ d × ℕ

def prepare (S B q t : ℕ) : Engine :=
  let p := if q = 2 then auxiliary S else q
  let T := bank (generate B p)
  let low := decide (q = 2)
  fun _ => crop B p t low T

def cropCost (B t d : ℕ) := squareCost B t (Nat.clog 4 d) + 2*d^2*t

theorem prepare_eq (S B q t d : ℕ) (A C : Sq ℕ d) :
    prepare S B q t d A C = (MomentGrid.square S B q A C,cropCost B t d) := by
  by_cases h : q = 2
  · simp only [prepare,ite_eq_left h,crop,multiply_eq,hold_eq,decide_eq_true_eq,MomentGrid.square,
      Rank48.binary,Rank48.square,cropCost]
  · simp only [prepare,ite_eq_right h,crop,multiply_eq,hold_eq,decide_eq_true_eq,MomentGrid.square,
      Rank48.square,cropCost]

end DyadicRank.Shared
