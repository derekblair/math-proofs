import URMPostorderGraphSignedRows

/-!
Signed competition on little-endian words. Overwrite the comparison
at each unequal pair, reversing the sense at the sign. A unary
counter locates the sign. The remaining padding is copied as data.
Moving both backups together disposes of the loser in the return pass.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Duel
open Trial (Word)
variable {n R : Nat}

def update (lt a b : Bool) := if a = b then lt else b

inductive State where
  | read (n : Nat) (lt : Bool) (x y a b : Word)
  | pad (lt : Bool) (x y a b : Word)
  | back (lt : Bool) (a b z : Word)
  | done (z : Word)
  deriving DecidableEq, Repr

def step : State → Option State
  | .read (k+1) lt (x::xs) (y::ys) a b =>
    some (.read k (update lt x y) xs ys (x::a) (y::b))
  | .read 0 lt (x::xs) (y::ys) a b =>
    some (.pad (update lt y x) xs ys (x::a) (y::b))
  | .pad lt (x::xs) (y::ys) a b => some (.pad lt xs ys (x::a) (y::b))
  | .pad lt [] [] a b => some (.back lt a b [])
  | .back lt (x::xs) (y::ys) z => some (.back lt xs ys ((if lt then y else x)::z))
  | .back _ [] [] z => some (.done z)
  | _ => none

def cells : State → Nat
  | .read k _ x y a b => 3+k+x.length+y.length+a.length+b.length
  | .pad _ x y a b => 3+x.length+y.length+a.length+b.length
  | .back _ a b z => 3+a.length+b.length+z.length
  | .done z => 3+z.length

theorem conserve (x y : State) (e : step x = some y) : cells y ≤ cells x := by
  unfold step at e
  split at e <;> cases e <;> simp only [cells,List.length_cons,List.length_nil] <;> omega

private theorem snoc (b : Bool) (x : BitVec n) :
    word (BitVec.cons b x) = word x ++ [b] := by
  unfold word
  rw [List.ofFn_succ_last]
  have e (i : Fin n) : i.val ≠ n := Nat.ne_of_lt i.isLt
  simp only [BitVec.getLsbD_cons,Fin.val_castSucc,e,ite_false,Fin.val_last,ite_true]

private theorem unsigned (x y : BitVec n) (a b : Bool) :
    update (decide (x.toNat < y.toNat)) a b =
      decide ((BitVec.cons a x).toNat < (BitVec.cons b y).toNat) := by
  have := x.isLt
  have := y.isLt
  cases a <;> cases b <;>
    simp only [update,BitVec.toNat_cons',Bool.toNat_true,Bool.toNat_false,Nat.shiftLeft_eq,
      Nat.zero_mul,Nat.one_mul,ite_true,Bool.true_eq_false,Bool.false_eq_true,ite_false] <;>
    apply Bool.eq_iff_iff.mpr <;> simp <;> omega

private theorem signed (x y : BitVec n) (a b : Bool) :
    update (decide (x.toNat < y.toNat)) b a =
      decide ((BitVec.cons a x).toInt < (BitVec.cons b y).toInt) := by
  have := x.isLt
  have := y.isLt
  cases a <;> cases b <;>
    simp only [update,BitVec.toInt_eq_msb_cond,BitVec.msb_cons,BitVec.toNat_cons',
      Bool.toNat_true,Bool.toNat_false,Nat.shiftLeft_eq,Nat.pow_succ,Nat.zero_mul,Nat.one_mul,
      ite_true,Bool.true_eq_false,Bool.false_eq_true,ite_false] <;>
    apply Bool.eq_iff_iff.mpr <;> simp [-Int.natCast_pow] <;> omega

private theorem read (x y : BitVec n) (k : Nat) (xs ys : Word) :
    Run step (.read (n+k) false (word x ++ xs) (word y ++ ys) [] []) n
      (.read k (decide (x.toNat < y.toNat)) xs ys (word x).reverse (word y).reverse) := by
  induction n generalizing k xs ys with
  | zero =>
    have hx : x.toNat = 0 := by have := x.isLt; omega
    have hy : y.toNat = 0 := by have := y.isLt; omega
    have empty (z : BitVec 0) : word z = [] := List.eq_nil_of_length_eq_zero (length_word _)
    simp only [hx,hy,empty,List.nil_append,List.reverse_nil,Nat.zero_add]
    exact .nil _
  | succ n ih =>
    rw [← BitVec.cons_msb_setWidth x,← BitVec.cons_msb_setWidth y,snoc,snoc,← unsigned,
      List.append_assoc,List.append_assoc,List.singleton_append,List.singleton_append,
      List.reverse_append,List.reverse_append,List.reverse_singleton,List.reverse_singleton,
      List.singleton_append,List.singleton_append,Nat.succ_add,← Nat.add_succ]
    exact (ih _ _ (k+1) _ _).append (.one rfl)

def start (n : Nat) (x y : Word) := State.read n false x y [] []

theorem compare (x y : BitVec (n+1)) (xs ys : Word) :
    Run step (start n (word x ++ xs) (word y ++ ys)) (n+1)
      (.pad (decide (x.toInt < y.toInt)) xs ys (word x).reverse (word y).reverse) := by
  rw [← BitVec.cons_msb_setWidth x,← BitVec.cons_msb_setWidth y,snoc,snoc,← signed,
    List.append_assoc,List.append_assoc,List.singleton_append,List.singleton_append,
    List.reverse_append,List.reverse_append,List.reverse_singleton,List.reverse_singleton,
    List.singleton_append,List.singleton_append]
  exact (read _ _ 0 _ _).append (.one rfl)

private theorem pad (lt : Bool) (xs a b : Word) :
    Run step (.pad lt xs xs a b) (xs.length+1)
      (.back lt (xs.reverse ++ a) (xs.reverse ++ b) []) := by
  induction xs generalizing a b with
  | nil => exact .one rfl
  | cons x xs ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.append_assoc,
      List.singleton_append,List.singleton_append]
    exact .next rfl (ih _ _)

private theorem back (lt : Bool) (a b z : Word) (eq : a.length = b.length) :
    Run step (.back lt a b z) (a.length+1) (.done ((if lt then b else a).reverse ++ z)) := by
  induction a generalizing b z with
  | nil =>
    cases b with
    | nil => cases lt <;> exact .one rfl
    | cons => simp at eq
  | cons x a ih =>
    cases b with
    | nil => simp at eq
    | cons y b =>
      have len := Nat.succ.inj eq
      cases lt <;> simp only [ite_true,Bool.false_eq_true,ite_false,List.reverse_cons,
        List.append_assoc,List.singleton_append,List.length_cons] <;> exact .next rfl (ih _ _ len)

def time (R : Nat) := 2*R+2
def space (n R : Nat) := 3+n+2*R

private theorem span {x y : State} {m B : Nat} (r : Run step x m y) (le : cells x ≤ B) :
    Span step cells B x m y := by
  induction r with
  | nil => exact .stop le
  | next e _ ih => exact .next le e (ih (Nat.le_trans (conserve _ _ e) le))

theorem pass (x y : BitVec (n+1)) (room : n+1 ≤ R) :
    let a := Bitmap.pad R x
    let b := Bitmap.pad R y
    Span step cells (space n R) (start n a b) (time R)
      (.done (Bitmap.compete (n+1) R a b)) := by
  intro a b
  let p := List.replicate (R-(n+1)) false
  have lp : p.length = R-(n+1) := List.length_replicate
  have la : a.length = R := by
    rw [show a = word x ++ p from rfl,List.length_append,length_word,lp]; omega
  have lb : b.length = R := by
    rw [show b = word y ++ p from rfl,List.length_append,length_word,lp]; omega
  let lt := decide (x.toInt < y.toInt)
  have first : Run step (start n a b) (n+1+(p.length+1)) (.back lt a.reverse b.reverse []) := by
    have r := (compare x y p p).append (pad lt p _ _)
    simp only [a,b,Bitmap.pad,List.reverse_append]
    exact r
  have last := back lt a.reverse b.reverse [] (by rw [List.length_reverse,List.length_reverse,la,lb])
  have win : Bitmap.compete (n+1) R a b = (if lt then b.reverse else a.reverse).reverse ++ [] := by
    change Bitmap.compete (n+1) R (Bitmap.pad R x) (Bitmap.pad R y) = _
    rw [Bitmap.compete,Bitmap.unpad,Bitmap.unpad,List.append_nil]
    by_cases h : x.toInt < y.toInt
    · rw [Int.max_eq_right (Int.le_of_lt h),BitVec.ofInt_toInt,ite_eq_left (decide_eq_true h),
        List.reverse_reverse]
    · rw [Int.max_eq_left (Int.le_of_not_gt h),BitVec.ofInt_toInt,
        ite_eq_right (mt of_decide_eq_true h),List.reverse_reverse]
  rw [win,show time R = n+1+(p.length+1)+(a.reverse.length+1) by
    rw [time,List.length_reverse,la,lp]; omega]
  exact span (first.append last) (by simp only [start,cells,la,lb,space,List.length_nil]; omega)

end URMBitRun.Graph.Duel

#print axioms URMBitRun.Graph.Duel.step
#print axioms URMBitRun.Graph.Duel.conserve
#print axioms URMBitRun.Graph.Duel.compare
#print axioms URMBitRun.Graph.Duel.pass
