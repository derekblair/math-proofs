import Std

namespace TripodTerminal
structure Flux where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
deriving Inhabited, BEq, Repr, DecidableEq

def disj (x y : Flux) : Bool :=
  ((x.a &&& y.a) ||| (x.b &&& y.b) ||| (x.c &&& y.c) ||| (x.d &&& y.d)) == 0

def wordSize (x : UInt64) : Nat :=
  (List.range 64).countP fun i => (x >>> i.toUInt64) &&& 1 == 1

def Flux.size (x : Flux) := wordSize x.a + wordSize x.b + wordSize x.c + wordSize x.d

-- Treat the two coordinate-fiber properties independently.
def Flux.contains (f : Flux) (i : Nat) : Bool :=
  let x := if i < 64 then f.a else if i < 128 then f.b else if i < 192 then f.c else f.d
  ((x >>> (i % 64).toUInt64) &&& 1) == 1

def Flux.vertical (f : Flux) := (List.range 16).any fun i =>
  (List.range 16).all fun j => f.contains (16*i+j)

def Flux.horizontal (f : Flux) := (List.range 16).any fun j =>
  (List.range 16).all fun i => f.contains (16*i+j)

def Flux.rich (f : Flux) := f.vertical || f.horizontal

-- Exactly the 18 clipped Pareto codes in the data interchange convention.
def cuts : Array (List (Nat × Nat)) :=
  #[[],[(0,0)],[(0,1)],[(1,0)],[(1,1)],[(1,2)],[(2,1)],[(2,2)],
       [(2,3)],[(3,2)],[(3,3)],[(3,4)],[(4,3)],[(4,4)],
       [(0,1),(1,0)],[(1,2),(2,1)],[(2,3),(3,2)],[(3,4),(4,3)]]

def compat (a b : UInt8) := (cuts[a.toNat]?.getD []).any fun (x,y) =>
  (cuts[b.toNat]?.getD []).any fun (z,w) => x+z ≥ 4 && y+w ≥ 4

def compatTable : Array Bool :=
  Array.ofFn (n := 18*18) fun i => compat (i.val / 18).toUInt8 (i.val % 18).toUInt8

def compatFast (a b : UInt8) : Bool :=
  if a.toNat < 18 && b.toNat < 18 then compatTable[a.toNat * 18 + b.toNat]!
  else false

@[csimp] theorem compat_eq_fast : compat = compatFast := by
  funext a b
  by_cases ha : a.toNat < 18 <;> by_cases hb : b.toNat < 18
  · have hi : a.toNat * 18 + b.toNat < 18 * 18 := by omega
    have q : (a.toNat * 18 + b.toNat) / 18 = a.toNat := by omega
    simp [compatFast, ha, hb, compatTable, getElem!_pos, hi, q, Nat.add_mod, Nat.mod_eq_of_lt hb]
  · simp [compatFast, compat, ha, hb, cuts]
  · simp [compatFast, compat, ha, hb, cuts]
  · simp [compatFast, compat, ha, hb, cuts]

structure Sig where
  lo : UInt64
  hi : UInt64
deriving Inhabited, BEq, ReflBEq, LawfulBEq, Hashable, Repr

def Sig.get (a : Sig) (i : Nat) : UInt8 :=
  if i < 12 then (((a.lo >>> (5*i).toUInt64) &&& 31).toUInt8)
  else (((a.hi >>> (5*(i-12)).toUInt64) &&& 31).toUInt8)

def robust (a b : Sig) : Bool :=
  (List.range 15).all fun m => compat (a.get (m+1)) (b.get (m+1))

def good (x y : Flux) : Bool :=
  (x.rich && !y.rich && decide (248 ≤ x.size) && decide (y.size ≤ 8)) ||
  (y.rich && !x.rich && decide (248 ≤ y.size) && decide (x.size ≤ 8))

def commonAnd (x y : Flux) : Flux :=
  ⟨x.a &&& y.a, x.b &&& y.b, x.c &&& y.c, x.d &&& y.d⟩

def Sub (x y : Flux) : Prop :=
  x.a &&& y.a = x.a ∧ x.b &&& y.b = x.b ∧
  x.c &&& y.c = x.c ∧ x.d &&& y.d = x.d

private theorem word_left (x y : UInt64) : (x &&& y) &&& x = (x &&& y) := by
  rw [show (x &&& y) &&& x = (x &&& x) &&& y by ac_rfl, UInt64.and_self]

theorem sub_left (x y : Flux) : Sub (commonAnd x y) x :=
  ⟨word_left _ _, word_left _ _, word_left _ _, word_left _ _⟩

theorem sub_right (x y : Flux) : Sub (commonAnd x y) y := by
  simp [Sub, commonAnd, UInt64.and_assoc]

private theorem word_trans {a b c : UInt64} (h : a &&& b = a)
    (k : b &&& c = b) : a &&& c = a := calc
  a &&& c = (a &&& b) &&& c := by rw [h]
  _ = a := by rw [UInt64.and_assoc, k, h]

theorem sub_trans {x y z : Flux} (h : Sub x y) (k : Sub y z) : Sub x z :=
  ⟨word_trans h.1 k.1, word_trans h.2.1 k.2.1,
    word_trans h.2.2.1 k.2.2.1, word_trans h.2.2.2 k.2.2.2⟩

private theorem word_disj {a b x y : UInt64} (hx : a &&& x = a)
    (hy : b &&& y = b) (h : x &&& y = 0) : a &&& b = 0 := calc
  a &&& b = (a &&& x) &&& (b &&& y) := by rw [hx,hy]
  _ = (a &&& b) &&& (x &&& y) := by ac_rfl
  _ = 0 := by rw [h]; simp

theorem disj_sub {a b x y : Flux} (hx : Sub a x) (hy : Sub b y)
    (h : disj x y = true) : disj a b = true := by
  simp only [disj, beq_iff_eq, UInt64.or_eq_zero_iff] at h ⊢
  exact ⟨⟨⟨word_disj hx.1 hy.1 h.1.1.1, word_disj hx.2.1 hy.2.1 h.1.1.2⟩,
    word_disj hx.2.2.1 hy.2.2.1 h.1.2⟩, word_disj hx.2.2.2 hy.2.2.2 h.2⟩

theorem common_fold {x : Flux} (acc : Flux) (xs : List Flux)
    (hx : x ∈ xs ∨ Sub acc x) : Sub (xs.foldl commonAnd acc) x := by
  induction xs generalizing acc with
  | nil => simpa using hx
  | cons a as ih =>
    have hh : x ∈ as ∨ Sub (commonAnd acc a) x := by
      rcases hx with hx|hs
      · rcases List.mem_cons.mp hx with he|he
        · subst a
          exact Or.inr (sub_right _ _)
        · exact Or.inl he
      · exact Or.inr (sub_trans (sub_left _ _) hs)
    exact ih (commonAnd acc a) hh

structure Group where
  s : Sig
  fs : Array Flux
  common : Flux
  covered : ∀ x ∈ fs, Sub common x

def mkGroup (s : Sig) (fs : Array Flux) : Group :=
  ⟨s,fs,fs.toList.foldl commonAnd ⟨~~~0,~~~0,~~~0,~~~0⟩, by
    intro x hx
    apply common_fold
    exact Or.inl (by simpa using hx)⟩

def checkGroup (g h : Group) : Bool :=
  (!robust g.s h.s) || (!disj g.common h.common) ||
    g.fs.all (fun x => h.fs.all fun y => !disj x y || good x y)

def check (left right : Array Group) : Bool :=
  left.all fun a => right.all (checkGroup a)

theorem sound {left right : Array Group}
    (pass : check left right = true)
    {a b : Group} (ha : a ∈ left) (hb : b ∈ right)
    {x y : Flux} (hx : x ∈ a.fs) (hy : y ∈ b.fs)
    (hrob : robust a.s b.s = true) (hd : disj x y = true) : good x y = true := by
  have h := (Array.all_eq_true_iff_forall_mem.mp pass) a ha
  have hh := (Array.all_eq_true_iff_forall_mem.mp h) b hb
  have hcommon := disj_sub (a.covered x hx) (b.covered y hy) hd
  simp only [checkGroup, hrob, hcommon, Bool.not_true, Bool.false_or] at hh
  have hh' := (Array.all_eq_true_iff_forall_mem.mp hh) x hx
  have hh'' := (Array.all_eq_true_iff_forall_mem.mp hh') y hy
  simpa only [hd, Bool.not_true, Bool.false_or] using hh''

#print axioms sound
end TripodTerminal
