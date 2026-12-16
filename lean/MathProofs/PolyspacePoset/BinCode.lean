import MathProofs.PolyspacePoset.BitAdder
import MathProofs.PolyspacePoset.IdealCode

/-! Readout from a dense array of located histogram values. The code
depends on the dimension and addresses only. Each tested bit and
each word addition is executed on the indexed store. -/
namespace PolyspacePoset.Store
open Machine Serial

variable {m : Memory} {a b k n : ℕ} {t : File n ℕ}

def putBits (b : ℕ) (xs : List Bool) := emitList b (xs.map Formula.const)

theorem put_bits (b : ℕ) (xs : List Bool) (m : Memory) :
    Returns m b xs xs.length (xs.length+1) (run (putBits b xs) m) := by
  simpa only [List.map_id_fun,id_eq,Nat.mul_one,putBits] using
    emit_map m xs Formula.const id (b := b) (k := 1)
      (fun _ _ => ⟨Nat.zero_le _,le_rfl⟩) (fun _ _ => rfl)

def nonzero (a : ℕ) : ℕ → Formula
  | 0 => .const false
  | k+1 => .disj (.bit a) (nonzero (a+1) k)

theorem nonzero_bus (h : a+k ≤ b) : Bus b (4*k+1) (nonzero a k) := by
  induction k generalizing a with
  | zero => exact ⟨Nat.zero_le _,le_rfl⟩
  | succ k ih => exact ((Bus.bit (show a < b by omega)).disj
      (ih (a := a+1) (by omega))).mono (by omega)

theorem nonzero_ok {x : ℕ} (h : Holds m a (binary k x)) :
    (nonzero a k).eval m = hasOne k x := by
  induction k generalizing x a with
  | zero => rfl
  | succ k ih =>
    rw [binary,Holds.cons] at h
    rw [nonzero,Formula.eval_disj,Formula.eval,h.1,ih h.2,hasOne]

def slot (n a j : ℕ) := a+j*digits n

def BinsAt (m : Memory) (a : ℕ) (t : File n ℕ) :=
  ∀ j < n+1, Holds m (slot n a j) (binary (digits n) (locate natural t j).out.val)

theorem slot_end {j : ℕ} (h : j < n+1) :
    slot n a j + digits n ≤ a+(n+1)*digits n := by
  rw [slot,Nat.add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem BinsAt.keep {r : Memory} (h : BinsAt m a t) (e : Agree b m r)
    (space : a+(n+1)*digits n ≤ b) : BinsAt r a t :=
  fun j hj => (h j hj).agree e (by rw [binary_size]; exact (slot_end hj).trans space)

def sumCode (n a b : ℕ) : List ℕ → Code
  | [] => putBits b (binary (digits n) 0)
  | j::js => .seq (sumCode n a b js)
      (call (wordAdd n (slot n a j) b (b+digits n)) (b+digits n) b (digits n))

def sumFee (n k : ℕ) := (digits n+1) + k*(adderFee (digits n)+digits n)

theorem sum_ok (h : BinsAt m a t) (space : a+(n+1)*digits n ≤ b)
    (js : List ℕ) (ok : ∀ j ∈ js, j < n+1) :
    Returns m b (binary (digits n) (total js (locate natural t)).out.val)
      (sumFee n js.length) (sumFee n js.length) (run (sumCode n a b js) m) := by
  induction js with
  | nil =>
    have w := put_bits b (binary (digits n) 0) m
    rw [binary_size] at w
    simp only [sumCode,total,List.map_nil,foldAdd,ZMod.val_zero,List.length_nil,sumFee,
      zero_mul,add_zero]
    exact w.weaken (Nat.le_succ _) le_rfl
  | cons j js ih =>
    have r := ih (fun i hi => ok i (List.mem_cons_of_mem _ hi))
    have u := ok j List.mem_cons_self
    have y := word_add ((h.keep r.pre space) j u) r.out
      ((slot_end u).trans (space.trans (Nat.le_add_right ..))) le_rfl
    have z := y.pull (b := b) (k := digits n) (by rw [binary_size])
    rw [binary_size] at z
    have e : (total (j::js) (locate natural t)).out =
        (locate natural t j).out + (total js (locate natural t)).out :=
      addBits_out ..
    rw [e,sumCode,List.length_cons]
    exact (r.next z).weaken (by unfold sumFee; rw [Nat.succ_mul]; omega)
      (by unfold sumFee; rw [Nat.succ_mul]; omega)

def resultBits (n j : ℕ) := binary (n+1) j

theorem Returns.test_here {t s : ℕ} {xs : List Bool} {x y : Code} (hi : 1 ≤ s)
    (h : Returns m b xs t s (run (if m b then x else y) m)) :
    Returns m b xs (1+t) s (run (.branch b x y) m) := by
  cases e : m b <;> simp only [run,e,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;>
    exact ⟨h.pre,h.out,h.size,Nat.add_le_add_left h.steps _,
      max_le (by omega) h.extent⟩

def firstCode (n a b : ℕ) : List ℕ → Code
  | [] => putBits b (resultBits n 0)
  | j::js => .seq ((nonzero (slot n a j) (digits n)).emit b)
      (.branch b (putBits b (resultBits n j)) (firstCode n a b js))

def seekFee (n k : ℕ) := n+2+k*(4*digits n+2)

theorem first_ok (h : BinsAt m a t) (space : a+(n+1)*digits n ≤ b)
    (js : List ℕ) (ok : ∀ j ∈ js, j < n+1) :
    Returns m b (resultBits n ((js.find? (occupiedBit t)).getD 0))
      (seekFee n js.length) (seekFee n js.length) (run (firstCode n a b js) m) := by
  induction js generalizing m with
  | nil =>
    have w := put_bits b (resultBits n 0) m
    rw [resultBits,binary_size] at w
    exact w.weaken (by simp [seekFee]) (by simp [seekFee])
  | cons j js ih =>
    have u := ok j List.mem_cons_self
    have g := nonzero_bus ((slot_end u).trans space)
    let f := nonzero (slot n a j) (digits n)
    let r := (run (f.emit b) m).mem
    have x := (f.emitted g.1 m).weaken g.2 g.2
    have y := ih (h.keep x.pre space) (fun i hi => ok i (List.mem_cons_of_mem _ hi))
    have z := put_bits b (resultBits n j) r
    rw [resultBits,binary_size] at z
    have e : r b = occupiedBit t j := (Holds.bit.mp x.out).trans (nonzero_ok (h j u))
    have q : Returns r b (resultBits n (((j::js).find? (occupiedBit t)).getD 0))
        (1+seekFee n js.length) (seekFee n js.length)
        (run (.branch b (putBits b (resultBits n j)) (firstCode n a b js)) r) := by
      apply Returns.test_here (by unfold seekFee; omega)
      rw [e,List.find?_cons]
      cases occupiedBit t j
      · exact y
      · exact z.weaken (by unfold seekFee; omega) (by unfold seekFee; omega)
    rw [firstCode,List.length_cons]
    exact (x.next q).weaken (by unfold seekFee; rw [Nat.succ_mul js.length]; omega)
      (by unfold seekFee; rw [Nat.succ_mul js.length]; omega)

def readCode (n a b : ℕ) := Code.seq (sumCode n a b (List.range (n+1)))
  (firstCode n a (b+digits n) (List.range (n+1)))

def readFee (n : ℕ) := sumFee n (n+1) + (digits n + seekFee n (n+1))

theorem read_ok (h : BinsAt m a t) (space : a+(n+1)*digits n ≤ b) :
    Returns m b (binary (digits n) (readout t).out.1 ++ resultBits n (readout t).out.2)
      (readFee n) (readFee n) (run (readCode n a b) m) := by
  have x := sum_ok h space (List.range (n+1)) (fun _ hj => List.mem_range.mp hj)
  have y := first_ok (h.keep x.pre space) (space.trans (Nat.le_add_right b (digits n)))
    (List.range (n+1)) (fun _ hj => List.mem_range.mp hj)
  rw [List.length_range] at x y
  have z := x.pair (by rw [binary_size]; exact y :
    Returns _ (b+(binary (digits n) (total (List.range (n+1)) (locate natural t)).out.val).length)
      _ _ _ (run (firstCode n a (b+digits n) (List.range (n+1))) _))
  rw [binary_size] at z
  exact z.weaken (by unfold readFee; omega) (by unfold readFee; omega)

end PolyspacePoset.Store
