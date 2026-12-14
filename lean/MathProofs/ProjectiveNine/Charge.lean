import MathProofs.ProjectiveNine.Palette

/-! The dual certificates are integral linear combinations of local and global
counts. A row charges each face, each vertex and a single constant term. -/
namespace ProjectiveNine

def bit (i x : ℕ) : ℤ := if x = i then 1 else 0

def Corner.times (q : Corner) (i : ℕ) := bit i q.x + bit i q.y + bit i q.z

def Corner.links (q : Corner) (i j : ℕ) : ℤ :=
  let edge := fun x y => bit (min i j) x * bit (max i j) y
  edge q.x q.y + edge q.x q.z + edge q.y q.z

def Corner.special (q : Corner) (i : ℕ) : ℤ :=
  if q.x = 0 then q.c * q.times i else 0

structure Row where
  base : ℤ
  face : ℕ → ℤ
  site : Corner → ℤ

structure Survey (F V : Type) where
  face : F → ℕ
  site : V → Corner

variable {F V : Type} [Fintype F] [Fintype V]

def Survey.sum (s : Survey F V) (r : Row) : ℤ :=
  r.base + (∑ f, r.face (s.face f)) + ∑ v, r.site (s.site v)

/-- Index 18 counts unmarked vertices. The lower indices count face types. -/
def weight (i : ℕ) : Row :=
  if i = 18 then ⟨0,fun _ => 0,fun q => q.c⟩ else ⟨0,bit i,fun _ => 0⟩

inductive Cut where
  | upper (i k : ℕ)
  | lower (i k : ℕ)
  deriving DecidableEq, Repr

def Cut.holds (s : Survey F V) : Cut → Prop
  | .upper i k => s.sum (weight i) ≤ k
  | .lower i k => k ≤ s.sum (weight i)

inductive Rule where
  | euler
  | degree (i : ℕ)
  | colour (i : ℕ)
  | nine
  | other
  | length (i : ℕ)
  | low
  | high
  | once (i : ℕ)
  | bound (cut : Cut)
  | empty (i : ℕ)
  | pair (i j k : ℕ)
  deriving Repr

def Rule.row : Rule → Row
  | .euler => ⟨-2,fun _ => 2,fun _ => -1⟩
  | .degree i => ⟨0,fun x => -(deg i : ℤ)*bit i x,fun q => q.times i⟩
  | .colour i => ⟨0,fun x => -(bare i : ℤ)*bit i x,fun q => q.c * q.times i⟩
  | .nine => ⟨-9,fun _ => 0,fun q => q.c⟩
  | .other => ⟨1,fun x => bit 4 x - 1,fun _ => 0⟩
  | .length i => ⟨0,fun x => 9*bit i x,fun q => -q.times i⟩
  | .low => ⟨0,fun x => 17*bit 16 x,fun q => ((q.c : ℤ)-2)*q.times 16⟩
  | .high => ⟨0,fun x => 6*bit 17 x,fun q => -(q.c : ℤ)*q.times 17⟩
  | .once i => ⟨0,fun x => -bit i x,fun q => q.special i⟩
  | .bound (.upper i k) => { weight i with base := -(k : ℤ) }
  | .bound (.lower i k) => ⟨k,fun x => -(weight i).face x,fun q => -(weight i).site q⟩
  | .empty i => ⟨0,fun _ => 0,fun q => q.times i⟩
  | .pair i j k =>
      ⟨0,fun x => -(if i = j then (k : ℤ)-1 else 2*k)*bit j x,fun q => q.links i j⟩

/-- The geometric part of the proof will supply these inequalities for the
actual faces and vertices, prior to any case split. -/
structure Sound (s : Survey F V) : Prop where
  range : ∀ f, s.face f < 18
  legal : ∀ v, (s.site v).Legal
  euler : s.sum Rule.euler.row = 0
  degree : ∀ i, i < 16 → s.sum (Rule.degree i).row = 0
  colour : ∀ i, i < 16 → s.sum (Rule.colour i).row = 0
  nine : s.sum Rule.nine.row ≤ 0
  other : s.sum Rule.other.row ≤ 0
  length : ∀ i, i = 16 ∨ i = 17 → s.sum (Rule.length i).row ≤ 0
  low : s.sum Rule.low.row ≤ 0
  high : s.sum Rule.high.row ≤ 0
  once : ∀ i, i ∈ [7,11,14,15,17] → s.sum (Rule.once i).row ≤ 0
  empty : ∀ i, i < 18 → Cut.holds s (.upper i 0) → s.sum (Rule.empty i).row ≤ 0
  pair : ∀ i j k, i < 18 → j < 18 → Cut.holds s (.upper i k) →
    s.sum (Rule.pair i j k).row ≤ 0

def permitted (path : List Cut) (m : ℤ) : Rule → Bool
  | .euler => true
  | .degree i | .colour i => i < 16
  | .length i => 0 ≤ m && (i == 16 || i == 17)
  | .once i => 0 ≤ m && [7,11,14,15,17].contains i
  | .bound c => 0 ≤ m && path.contains c
  | .empty i => 0 ≤ m && i < 18 && path.contains (.upper i 0)
  | .pair i j k => 0 ≤ m && i < 18 && j < 18 && path.contains (.upper i k)
  | _ => decide (0 ≤ m)

theorem Cut.nonpos {s : Survey F V} {c : Cut} (h : c.holds s) :
    s.sum (Rule.bound c).row ≤ 0 := by
  have z (i : ℕ) : (weight i).base = 0 := by unfold weight; split <;> rfl
  cases c <;> simp only [Cut.holds,Survey.sum,z,Rule.row,Finset.sum_neg_distrib] at h ⊢ <;> omega

theorem permitted_nonpos {s : Survey F V} (g : Sound s) {path : List Cut}
    (a : ∀ c ∈ path, Cut.holds s c) {m : ℤ} {r : Rule} (h : permitted path m r = true) :
    m * s.sum r.row ≤ 0 := by
  cases r <;> simp only [permitted,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    beq_iff_eq,List.contains_iff_mem] at h
  · rw [g.euler,mul_zero]
  · rw [g.degree _ h,mul_zero]
  · rw [g.colour _ h,mul_zero]
  · exact mul_nonpos_of_nonneg_of_nonpos h g.nine
  · exact mul_nonpos_of_nonneg_of_nonpos h g.other
  · exact mul_nonpos_of_nonneg_of_nonpos h.1 (g.length _ h.2)
  · exact mul_nonpos_of_nonneg_of_nonpos h g.low
  · exact mul_nonpos_of_nonneg_of_nonpos h g.high
  · exact mul_nonpos_of_nonneg_of_nonpos h.1 (g.once _ h.2)
  · exact mul_nonpos_of_nonneg_of_nonpos h.1 (Cut.nonpos (a _ h.2))
  · exact mul_nonpos_of_nonneg_of_nonpos h.1.1 (g.empty _ h.1.2 (a _ h.2))
  · exact mul_nonpos_of_nonneg_of_nonpos h.1.1.1 (g.pair _ _ _ h.1.1.2 h.1.2 (a _ h.2))

end ProjectiveNine
