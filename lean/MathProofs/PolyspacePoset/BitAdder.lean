import MathProofs.PolyspacePoset.Tally

/-! A ripple adder on two read-only input words. Each column saves
one carry bit, writes a low bit and recurses on the high bits. Explicit
transfers compact the results. -/
namespace PolyspacePoset.Store
open Machine Serial

variable {n a b i j k t s u v : ℕ} {m : Memory} {p q : Code} {xs ys : List Bool}

theorem Returns.next (h : Returns m b xs t s (run p m))
    (g : Returns (run p m).mem b ys u v (run q (run p m).mem)) :
    Returns m b ys (t+u) (max s v) (run (.seq p q) m) :=
  ⟨h.pre.trans g.pre,g.out,g.size.trans (le_max_right ..),Nat.add_le_add h.steps g.steps,
    max_le (h.extent.trans (by omega)) (g.extent.trans (by omega))⟩

def oddTwo (x y : Formula) := Formula.conj (.disj x y) (.nand x y)
def oddThree (x y c : Formula) := oddTwo (oddTwo x y) c
def majority (x y c : Formula) := Formula.disj (.conj x y) (.conj (.disj x y) c)

theorem sums_bus {x y c : Formula} (hx : Bus b 1 x) (hy : Bus b 1 y) (hc : Bus b 1 c) :
    Bus b 28 (oddThree x y c) ∧ Bus b 15 (majority x y c) := by
  have g := (hx.disj hy).conj (hx.nand hy)
  exact ⟨(g.disj hc).conj (g.nand hc),(hx.conj hy).disj ((hx.disj hy).conj hc)⟩

theorem sums_eval (x y c : Formula) (m : Memory) :
    let z := (x.eval m).toNat + (y.eval m).toNat + (c.eval m).toNat
    (oddThree x y c).eval m = decide (z%2 = 1) ∧ ((majority x y c).eval m).toNat = z/2 := by
  simp only [oddThree,oddTwo,majority,Formula.eval_conj,Formula.eval_disj,Formula.eval]
  cases x.eval m <;> cases y.eval m <;> cases c.eval m <;> decide

def adder (a i b : ℕ) (c : Formula) : ℕ → Code
  | 0 => .done
  | k+1 =>
    let carry := majority (.bit a) (.bit i) c
    let low := oddThree (.bit a) (.bit i) c
    .seq (carry.emit b) (call (.seq (low.emit (b+(k+1)))
      (adder (a+1) (i+1) (b+(k+1)+1) (.bit b) k)) (b+(k+1)) b (k+1))

def adderFee (k : ℕ) := k*(k+44)

theorem mod_bit (x : ℕ) : (decide (x%2 = 1)).toNat = x%2 := by
  rcases Nat.mod_two_eq_zero_or_one x with e|e <;> simp [e]

theorem ripple_cons (k x y c : ℕ) :
    let z := x%2 + y%2 + c
    binary (k+1) (ripple (k+1) x y c).out =
      decide (z%2 = 1) :: binary k (ripple k (x/2) (y/2) (z/2)).out := by
  have u (z r : ℕ) : (z%2+2*r)%2 = z%2 := by omega
  have w (z r : ℕ) : (z%2+2*r)/2 = r := by omega
  simp only [ripple,binary,u,w]

theorem adder_ok {x y : ℕ} {c : Formula} (hx : Holds m a (binary k x))
    (hy : Holds m i (binary k y)) (ha : a+k ≤ b) (hi : i+k ≤ b) (hc : Bus b 1 c) :
    Returns m b (binary k (ripple k x y (c.eval m).toNat).out)
      (adderFee k) (adderFee k) (run (adder a i b c k) m) := by
  induction k generalizing m a i b c x y with
  | zero =>
    exact ⟨Agree.refl b m,fun _ h => False.elim (by simp [binary] at h),
      Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | succ k ih =>
    rw [binary,Holds.cons] at hx hy
    let f := oddThree (.bit a) (.bit i) c
    let g := majority (.bit a) (.bit i) c
    let d := b+(k+1)
    let r := (run (g.emit b) m).mem
    let w := (run (f.emit d) r).mem
    obtain ⟨hf,hg⟩ := sums_bus (Bus.bit (show a < b by omega)) (Bus.bit (show i < b by omega)) hc
    obtain ⟨e,u⟩ := sums_eval (.bit a) (.bit i) c m
    simp only [Formula.eval,hx.1,hy.1,mod_bit] at e u
    have h := (g.emitted hg.1 m).weaken hg.2 hg.2
    have l := (f.emitted (hf.1.trans (Nat.le_add_right b (k+1))) r).weaken hf.2 hf.2
    have high : Agree b m w := h.pre.trans (l.pre.less (by omega))
    have carry : ((Formula.bit b).eval w).toNat = (x%2+y%2+(c.eval m).toNat)/2 := by
      have t : w b = g.eval m := (l.pre b (by omega)).symm.trans (Holds.bit.mp h.out)
      rw [Formula.eval,t]
      exact u
    have out := ih (b := d+1) (hx.2.agree high (by rw [binary_size]; omega))
      (hy.2.agree high (by rw [binary_size]; omega)) (by unfold d; omega)
      (by unfold d; omega) (Bus.bit (show b < d+1 by unfold d; omega))
    rw [carry] at out
    rw [← f.agrees h.pre hf.1,show f.eval m = _ from e] at l
    have combined := l.pair out
    have pull := combined.pull (b := b) (k := k+1) (by simp [binary_size])
    simp only [List.length_append,List.length_singleton,binary_size,Nat.add_comm 1 k] at pull
    rw [adder,ripple_cons]
    apply (h.next pull).weaken
    · unfold adderFee; nlinarith
    · unfold adderFee
      apply max_le
      · nlinarith
      · nlinarith [max_le (show 28 ≤ k*(k+44)+28 by omega)
          (show 1+k*(k+44) ≤ k*(k+44)+28 by omega)]

def wordAdd (n a i b : ℕ) := adder a i b (.const false) (digits n)

theorem word_add {x y : Word n} (hx : Holds m a (binary (digits n) x.val))
    (hy : Holds m i (binary (digits n) y.val)) (ha : a+digits n ≤ b) (hi : i+digits n ≤ b) :
    Returns m b (binary (digits n) (x+y).val)
      (adderFee (digits n)) (adderFee (digits n)) (run (wordAdd n a i b) m) := by
  have h := adder_ok hx hy ha hi (c := .const false) ⟨Nat.zero_le _,le_rfl⟩
  rw [(ripple_spec ..).1,show (Formula.eval m (.const false)).toNat = 0 from rfl,
    Nat.add_zero,show (x.val+y.val)%2^digits n = (x+y).val from (ZMod.val_add x y).symm] at h
  exact h

end PolyspacePoset.Store
