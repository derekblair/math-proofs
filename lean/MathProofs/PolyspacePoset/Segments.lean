import MathProofs.PolyspacePoset.BitResults

/-! A relocatable bit program can be placed anywhere after its inputs.
The quantifier over scratch memories is essential when a sequence
reuses addresses written by an earlier program. -/
namespace PolyspacePoset.Store
open Machine Serial

abbrev Segment := ℕ → Code

def Builds (m : Memory) (a : ℕ) (p : Segment) (xs : List Bool) (t : ℕ) :=
  ∀ ⦃r b⦄, Agree a m r → a ≤ b → Returns r b xs t t (run (p b) r)

def bits {n : ℕ} (x : Word n) := binary (digits n) x.val
def Gives {n : ℕ} (m : Memory) (a : ℕ) (p : Segment) (x : Word n) (t : ℕ) :=
  Builds m a p (bits x) t

variable {m r : Memory} {a b c n t u v : ℕ} {p q : Segment} {xs ys : List Bool} {x : Word n}

theorem bits_length (x : Word n) : (bits x).length = digits n := binary_size ..

theorem Builds.start (h : Builds m a p xs t) :
    Returns m a xs t t (run (p a) m) := h (Agree.refl a m) le_rfl

theorem Builds.shift (h : Builds m a p xs t) (e : Agree a m r) (k : a ≤ b) :
    Builds r b p xs t := fun {_ _} g l => h (e.trans (g.less k)) (k.trans l)

theorem Builds.more (h : Builds m a p xs t) (k : t ≤ u) :
    Builds m a p xs u := fun {_ _} e l => (h e l).weaken k k

def writeBits (xs : List Bool) : Segment := fun b => putBits b xs

theorem written (xs : List Bool) : Builds m a (writeBits xs) xs (xs.length+1) :=
  fun {_ b} _ _ => (put_bits b xs _).weaken (Nat.le_succ _) le_rfl

def blockCopy (i w : ℕ) : Segment := fun b => transfer i b w

theorem copy_segment (h : Holds m c xs) (k : c+xs.length ≤ a) :
    Builds m a (blockCopy c xs.length) xs xs.length := by
  intro r b e l
  have d : Apart c xs.length b xs.length := .inl (k.trans l)
  have g := transfer_spec r d
  exact ⟨g.stable.prefix,transfer_holds (h.agree e k) d,le_rfl,g.ticks.le,
    g.top.trans (max_le (by omega) le_rfl)⟩

def cat (k : ℕ) (p q : Segment) : Segment := fun b => .seq (p b) (q (b+k))

theorem Builds.cat (h : Builds m a p xs t) (g : Builds m a q ys u) {k : ℕ} (l : xs.length = k) :
    Builds m a (Store.cat k p q) (xs++ys) (t+u) := by
  subst k
  intro r b e f
  have w := h e f
  have z := g (e.trans (w.pre.less f)) (f.trans (Nat.le_add_right b xs.length))
  have := w.size
  exact (w.pair z).weaken le_rfl (by omega)

/-- A temporary array of k bits starts at b. The continuation starts
after the array, with an optional gap for a wide result. Only the
returned segment is copied down. -/
def scope (k w : ℕ) (p q : Segment) : Segment :=
  fun b => .seq (p b) (call (q (b+k)) (b+k) b w)

theorem Builds.scope (h : Builds m a p xs t)
    {k w : ℕ} {q : ℕ → Segment} (len : ys.length = w) (fit : w ≤ k)
    (g : ∀ {r b}, Agree a m r → a ≤ b → Holds r b xs →
      Builds r (b+k) (q b) ys u) :
    Builds m a (fun b => Store.scope k w p (q b) b) ys (t+k+u+w) := by
  subst w
  intro r b e f
  have v := h e f
  have y := g (e.trans (v.pre.less f)) f v.out
  exact (v.next (y.start.pull (b := b) (k := k) fit)).weaken (by omega) (by omega)

def selectCode (f : Formula) (p q : Segment) : Segment :=
  fun b => .seq (f.emit b) (.branch b (p b) (q b))

theorem selected {f : Formula} {k : ℕ} (h : Bus a k f) (pos : 0 < t)
    (g : Builds m a (if f.eval m then p else q) xs t) :
    Builds m a (selectCode f p q) xs (k+1+t) := by
  intro r b e l
  have j := (f.emitted (h.1.trans l) r).weaken h.2 h.2
  have y := g (e.trans (j.pre.less l)) l
  have z := (Holds.bit.mp j.out).trans (f.agrees e h.1).symm
  have u : Returns (run (f.emit b) r).mem b xs (1+t) t
      (run (.branch b (p b) (q b)) (run (f.emit b) r).mem) := by
    apply Returns.test_here pos
    rw [z]
    cases v : f.eval m <;> rw [v] at y <;> exact y
  exact (j.next u).weaken (by omega) (by omega)

theorem Gives.more (h : Gives m a p x t) (k : t ≤ u) : Gives m a p x u :=
  Builds.more h k

theorem Gives.shift (h : Gives m a p x t) (e : Agree a m r) (k : a ≤ b) :
    Gives r b p x t := Builds.shift h e k

def constant (n x : ℕ) := writeBits (bits (x : Word n))
def loadWord (n c : ℕ) := blockCopy c (digits n)

theorem constant_ok (n x : ℕ) : Gives m a (constant n x) (x : Word n) (digits n+1) := by
  have g := written (m := m) (a := a) (bits (x : Word n))
  rw [bits_length] at g
  exact g

theorem load_ok (h : Holds m c (bits x)) (k : c+digits n ≤ a) :
    Gives m a (loadWord n c) x (digits n) := by
  have g := copy_segment (a := a) h (by rw [bits_length]; exact k)
  rw [bits_length] at g
  exact g

end PolyspacePoset.Store
