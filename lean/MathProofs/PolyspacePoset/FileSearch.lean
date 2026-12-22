import MathProofs.PolyspacePoset.KeyBits

/-! A bounded scan with a validity bit. Record keys and the search
key are in memory. All matching words contribute, even for files with
repeated keys. The scan stops after the last actual record. -/
namespace PolyspacePoset.Store
open Machine Serial

variable {α : Type} {n a i j w k : ℕ} {m : Memory} {enc : α → List Bool}
  {xs : File n α} {x : α}

def payload (enc : α → List Bool) (xs : File n α) :=
  xs.flatMap fun z => true :: (enc z.1 ++ bits z.2)

def Each (enc : α → List Bool) (w : ℕ) (x : α) (xs : File n α) :=
  ∀ z ∈ xs, (enc z.1).length = w ∧ (enc z.1 = enc x ↔ z.1 = x)

def stride (n w : ℕ) := 1+w+digits n
def scanItem (n i j w : ℕ) :=
  gated n (equalWire (i+1) j w) (loadWord n (i+1+w))

def itemFee (n w : ℕ) := 13*w+1+1+(digits n+(digits n+1))

theorem item_read {y : α} {v : Word n} (c : Compare α)
    (hy : Holds m (i+1) (enc y)) (hv : Holds m (i+1+w) (bits v))
    (hx : Holds m j (enc x)) (lx : (enc x).length = w) (ly : (enc y).length = w)
    (inj : enc y = enc x ↔ y = x) (endKey : j+w ≤ a) (endRow : i+stride n w ≤ a) :
    Gives m a (scanItem n i j w) (if c.check y x then v else 0) (itemFee n w) := by
  unfold stride at endRow
  have t := gated_ok (equal_bus (show i+1+w ≤ a by omega) endKey) (load_ok hv (by omega))
  have e : (equalWire (i+1) j w).eval m = c.check y x :=
    Bool.eq_iff_iff.mpr ((equal_read hy hx ly lx).trans (inj.trans (c.spec y x).symm))
  rw [e] at t
  exact t

def searchCode (n i j w : ℕ) : ℕ → Segment
  | 0 => constant n 0
  | k+1 => selectCode (.bit i) (combine false n (scanItem n i j w)
      (searchCode n (i+stride n w) j w k)) (constant n 0)

def searchFee (n w k : ℕ) := digits n+1+k*(2+itemFee n w+overhead n)

theorem search_rows (c : Compare α) (h : Holds m i (payload enc xs ++ [false]))
    (hx : Holds m j (enc x)) (lx : (enc x).length = w) (good : Each enc w x xs)
    (count : xs.length ≤ k) (endKey : j+w ≤ a) (cap : i+k*stride n w+1 ≤ a) :
    Gives m a (searchCode n i j w k) (locate c xs x).out (searchFee n w k) := by
  induction k generalizing i xs with
  | zero =>
    have z := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero count)
    subst xs
    exact (zero_ok n).more (by simp [searchFee])
  | succ k ih =>
    rw [Nat.succ_mul k] at cap
    rw [searchCode]
    have f := Bus.bit (show i < a by omega)
    cases xs with
    | nil =>
      have e : m i = false := (Holds.cons.mp h).1
      have t : Builds m a (if (Formula.bit i).eval m then combine false n
          (scanItem n i j w) (searchCode n (i+stride n w) j w k) else constant n 0)
          (bits (0 : Word n)) (digits n+1) := by
        rw [Formula.eval,e]; exact zero_ok n
      exact (selected f (by omega) t).more
        (by unfold searchFee; rw [Nat.succ_mul k]; omega)
    | cons z zs =>
      have r := good z List.mem_cons_self
      have l := r.1
      change Holds m i ((true :: (enc z.1 ++ bits z.2)) ++ payload enc zs ++ [false]) at h
      rw [List.append_assoc,List.cons_append,Holds.cons,List.append_assoc] at h
      obtain ⟨key,rest⟩ := split_holds h.2
      rw [l] at rest
      obtain ⟨v,next⟩ := split_holds rest
      rw [bits_length,show i+1+w+digits n = i+stride n w by unfold stride; omega] at next
      have p := item_read c key v hx lx l r.2 endKey (by omega)
      have q := ih next (fun y hy => good y (List.mem_cons_of_mem _ hy))
        (Nat.le_of_succ_le_succ count) (by omega)
      have u := p.add q
      have e : (locate c (z::zs) x).out =
          (if c.check z.1 x then z.2 else 0) + (locate c zs x).out := addBits_out ..
      rw [e]
      refine Builds.more (selected f (t := itemFee n w + searchFee n w k + overhead n)
        (by unfold itemFee; omega) ?_) ?_
      · rw [Formula.eval,h.1]; exact u
      · unfold searchFee; rw [Nat.succ_mul k]; omega

def queryCode (n i w k : ℕ) (xs : List Bool) : Segment := fun b =>
  scope (w+digits n) (digits n) (writeBits xs) (searchCode n i b w k) b

def queryFee (n w k : ℕ) := w+1+(w+digits n)+searchFee n w k+digits n

theorem query_ok (c : Compare α) (h : Holds m i (payload enc xs ++ [false]))
    (lx : (enc x).length = w) (good : Each enc w x xs)
    (count : xs.length ≤ k) (cap : i+k*stride n w+1 ≤ a) :
    Gives m a (queryCode n i w k (enc x)) (locate c xs x).out (queryFee n w k) := by
  have z := written (m := m) (a := a) (enc x)
  rw [lx] at z
  apply Builds.scope (q := fun b => searchCode n i b w k) z (bits_length _) (by omega)
  intro r b e l t
  have size : (payload enc xs).length = xs.length * stride n w := by
    clear h e l t cap count
    induction xs with
    | nil => simp [payload]
    | cons z zs ih =>
      change ((true :: (enc z.1 ++ bits z.2)) ++ payload enc zs).length = _
      rw [List.length_append,List.length_cons,List.length_append,(good z List.mem_cons_self).1,
        bits_length,ih (fun y hy => good y (List.mem_cons_of_mem _ hy)),List.length_cons,
        Nat.succ_mul zs.length]
      unfold stride
      omega
  have fit := Nat.mul_le_mul_right (stride n w) count
  exact search_rows c (h.agree e (by rw [List.length_append,size,List.length_singleton]; omega))
    t lx good count (by omega) (by omega)

theorem query_poly {f g : ℕ → ℕ} (p : Poly f) (q : Poly g) :
    Poly (fun n => queryFee n (f n) (g n)) := by
  have d := digits_poly
  have j := d.add (.const 1)
  have r := ((((Poly.const 13).mul p).add (.const 1)).add (.const 1)).add (d.add j)
  have s := j.add (q.mul (((Poly.const 2).add r).add overhead_poly))
  exact (((p.add (.const 1)).add (p.add d)).add s).add d

end PolyspacePoset.Store
