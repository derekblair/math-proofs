import MathProofs.PolyspacePoset.MaskCode

/-! Stable unary tally. The body runs once per mask bit. A true bit
inserts a one at the left end. A false bit appends a zero at the right.
Both alternatives copy the same saved tail to disjoint addresses. -/
namespace PolyspacePoset.Store

variable {a b i k l t s u v : ℕ} {m : Memory} {x y : Code} {xs ys : List Bool}

theorem Returns.then_lower (p : Returns m (b+k) xs t s (run x m))
    (q : Returns (run x m).mem b ys u v (run y (run x m).mem)) :
    Returns m b ys (t+u) (max (k+s) v) (run (.seq x y) m) :=
  ⟨(p.pre.less (Nat.le_add_right ..)).trans q.pre,q.out,q.size.trans (le_max_right ..),
    Nat.add_le_add p.steps q.steps,max_le (p.extent.trans (by omega)) (q.extent.trans (by omega))⟩

theorem Returns.test (hi : i < b)
    (h : Returns m b xs t s (run (if m i then x else y) m)) :
    Returns m b xs (1+t) s (run (.branch i x y) m) := by
  cases e : m i <;> simp only [run,e,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;>
    exact ⟨h.pre,h.out,h.size,Nat.add_le_add_left h.steps _,
      max_le (by omega) h.extent⟩

theorem copy_high (h : Holds m a xs) (lo : b+xs.length ≤ a) (hi : a+xs.length ≤ b+s) :
    Returns m b xs xs.length s (run (transfer a b xs.length) m) := by
  have d : Apart a xs.length b xs.length := .inr lo
  have q := transfer_spec m d
  exact ⟨q.stable.prefix,transfer_holds h d,by omega,q.ticks.le,q.top.trans (max_le hi (by omega))⟩

def insertBit (b k : ℕ) (v : Bool) : Code :=
  if v then .seq (.set b (.lit true)) (transfer (b+(k+1)) (b+1) k)
  else .seq (transfer (b+(k+1)) b k) (.set (b+k) (.lit false))

def pushBit (v : Bool) (xs : List Bool) := if v then true::xs else xs++[false]

theorem insert_ok (h : Holds m (b+(xs.length+1)) xs) (z : Bool) :
    Returns m b (pushBit z xs) (xs.length+1) (2*xs.length+1) (run (insertBit b xs.length z) m) := by
  cases z with
  | false =>
    have p := copy_high (b := b) (s := 2*xs.length+1) h (by omega) (by omega)
    have q := set_returns (m := (run (transfer (b+(xs.length+1)) b xs.length) m).mem)
      (b := b+xs.length) (g := .lit false) (Nat.zero_le _)
    exact (p.pair q).weaken le_rfl (by omega)
  | true =>
    have a := set_returns (m := m) (b := b) (g := .lit true) (Nat.zero_le _)
    have e : Stable m (run (.set b (.lit true)) m).mem b 1 :=
      fun j hj => ite_eq_right (by omega : j ≠ b)
    have p := copy_high (b := b+1) (s := 2*xs.length)
      (h.stable e (.inr (by omega))) (by omega) (by omega)
    exact (a.pair p).weaken (by omega) (by simp only [List.length_singleton]; omega)

def sorted : List Bool → List Bool
  | [] => []
  | z::xs => pushBit z (sorted xs)

theorem sorted_length (xs : List Bool) : (sorted xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons z xs ih => cases z <;> simp [sorted,pushBit,ih]

def tally (i b : ℕ) : ℕ → Code
  | 0 => .done
  | k+1 => .seq (tally (i+1) (b+(k+1)) k)
      (.branch i (insertBit b k true) (insertBit b k false))

theorem tally_ok (h : Holds m i xs) (a : i+xs.length ≤ b) :
    Returns m b (sorted xs) (xs.length*(xs.length+2)) (xs.length*xs.length)
      (run (tally i b xs.length) m) := by
  induction xs generalizing b i with
  | nil => exact ⟨Agree.refl b m,fun _ j => False.elim (by simp [sorted] at j),Nat.zero_le _,
      Nat.zero_le _,Nat.zero_le _⟩
  | cons z xs ih =>
    rw [List.length_cons] at a ⊢
    obtain ⟨e,g⟩ := Holds.cons.mp h
    have p := ih (b := b+(xs.length+1)) g (by omega)
    let r := (run (tally (i+1) (b+(xs.length+1)) xs.length) m).mem
    have f : r i = z := (p.pre i (by omega)).symm.trans e
    have w : Holds r (b+((sorted xs).length+1)) (sorted xs) := by rw [sorted_length]; exact p.out
    have u := insert_ok w z
    rw [sorted_length] at u
    have q := Returns.test (m := r) (i := i) (x := insertBit b xs.length true)
      (y := insertBit b xs.length false) (b := b) (xs := pushBit z (sorted xs))
      (t := xs.length+1) (s := 2*xs.length+1) (by omega)
      (by rw [f]; cases z <;> exact u)
    rw [tally,sorted]
    exact (p.then_lower q).weaken (by nlinarith) (by apply max_le <;> nlinarith)

def unary (w k : ℕ) := List.replicate k true ++ List.replicate (w-k) false

theorem sorted_unary (xs : List Bool) : sorted xs = unary xs.length (xs.count true) := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    have c := List.count_le_length (a := true) (l := xs)
    cases z with
    | true => simp [sorted,pushBit,unary,ih,List.replicate_succ]
    | false =>
      simp only [sorted,pushBit,Bool.false_eq_true,ite_false,ih,unary,List.length_cons,
        List.count_cons_of_ne (by decide : false ≠ true),List.append_assoc]
      rw [show xs.length+1-xs.count true = xs.length-xs.count true+1 by omega,
        List.replicate_succ']

open Machine
variable {n : ℕ} {p : Machine.Matrix n}

theorem count_flags (X : Finset (Point p)) : (flags X).count true = X.card := by
  let f := fun x : Point p => decide (x ∈ X)
  have h (xs : List (Point p)) : (xs.map f).count true = (xs.filter f).length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases e : f x <;> simp [e,ih]
  have e : ((numbered p).filter f).toFinset = X := by
    ext x
    have a := List.mem_toFinset.mp (numbered_all p x)
    simp [f,a]
  rw [← e,List.toFinset_card_of_nodup ((numbered_nodup p).filter f),← h]
  rw [e]
  simp only [flags,plane,numbered,List.map_map,Function.comp_def,f]

theorem cardinality {X : Finset (Point p)} (h : Holds m i (flags X)) (a : i+n ≤ b) :
    Returns m b (unary n X.card) (n*(n+2)) (n*n) (run (tally i b n) m) := by
  have q := tally_ok h (b := b) (by rwa [flags_length])
  rwa [sorted_unary,flags_length,count_flags] at q

end PolyspacePoset.Store
