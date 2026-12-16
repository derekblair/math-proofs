import MathProofs.TomarPencil.CoverBits

/-! A single exact-cover search for three problems. A tape gives a
pivot and branch addresses. A terminal address may encode a witness.
All choices at the pivot must be visited, including forced choices. -/
namespace TomarPencil.Uniform.Cover
open Finset

structure Run where
  advance : ℕ → ℕ → ℕ
  update : ℕ → ℕ → ℕ
  finish : ℕ → ℕ → ℕ → Bool

namespace Matrix
variable (M : Matrix) (D : Run) (tape : Word)

def branches (next : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (live left v w : ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, pending, _ => pending == 0
  | n+1, pending, pos =>
    let code := tape pos
    let j := code % 1024
    next (cut live (M.ban j)) (cut left (M.foot j))
      (D.advance j v) (D.update j w) (code / 1024) &&
    branches next live left v w n (cut pending (unit j)) (pos+1)

def visit : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, v, w, pos => D.finish v w pos
  | n+1, live, left, v, w, pos =>
    let code := tape pos
    let p := code % 256
    decide (p < M.size) && ((left >>> p) % 2 == 1) &&
    M.branches D tape (visit n) live left v w (code / 256)
      (live &&& M.col p) (pos+1)

def test (depth v w : ℕ) := M.visit D tape depth (low M.count) (low M.size) v w 0

variable {M D tape} {A R : Bag} {i p n live left v w pos pending : ℕ}

theorem branch {next : ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (h : M.branches D tape next live left v w n pending pos = true)
    (b : pending.testBit i = true) :
    ∃ k, next (cut live (M.ban i)) (cut left (M.foot i)) (D.advance i v) (D.update i w) k = true := by
  induction n generalizing pending pos with
  | zero => rw [branches,beq_iff_eq] at h; simp [h] at b
  | succ n ih =>
    rw [branches,Bool.and_eq_true] at h
    by_cases e : tape pos % 1024 = i
    · subst i; exact ⟨_,h.1⟩
    apply ih h.2
    exact cut_bit.mpr ⟨b,Bool.eq_false_iff.mpr fun t => e (unit_bit.mp t)⟩

/-- At any node, every remaining member of a given exact cover is live.
An object is free exactly when its unique covering member remains. -/
structure Ready (M : Matrix) (A R : Bag) (live left : ℕ) : Prop where
  sub : R ⊆ A
  active : ∀ i ∈ R, live.testBit i = true
  free : ∀ p < M.size, left.testBit p = true ↔ ∃ i ∈ R, p ∈ M.row i

theorem ready (h : M.Exact A) : M.Ready A A (low M.count) (low M.size) := by
  refine ⟨Subset.rfl,fun i a => low_bit.mpr (h.1 i a),fun p k => ?_⟩
  exact iff_of_true (low_bit.mpr k) (h.2 p k).exists

theorem Ready.step (t : M.Ready A R live left) (m : M.Valid) (h : M.Exact A)
    (b : i ∈ R) : M.Ready A (R.erase i) (cut live (M.ban i)) (cut left (M.foot i)) := by
  refine ⟨(erase_subset _ _).trans t.sub,?_,?_⟩
  · intro j a
    obtain ⟨d,u⟩ := mem_erase.mp a
    exact cut_bit.mpr ⟨t.active j u,h.separate (t.sub b) (t.sub u) d.symm m⟩
  intro p k
  rw [cut_bit,t.free p k,Bool.eq_false_iff,foot,ne_eq,listed]
  constructor
  · rintro ⟨⟨j,a,r⟩,s⟩
    exact ⟨j,mem_erase.mpr ⟨by rintro rfl; exact s r,a⟩,r⟩
  rintro ⟨j,a,r⟩
  obtain ⟨d,u⟩ := mem_erase.mp a
  exact ⟨⟨j,u,r⟩,fun s => d ((h.2 p k).unique ⟨t.sub u,r⟩ ⟨t.sub b,s⟩)⟩

theorem walk (m : M.Valid) (h : M.Exact A)
    (I : Bag → ℕ → ℕ → Prop)
    (step : ∀ R ⊆ A, ∀ i ∈ R, ∀ v w, I R v w →
      I (R.erase i) (D.advance i v) (D.update i w))
    (t : M.Ready A R live left) (size : R.card = n) (init : I R v w)
    (ok : M.visit D tape n live left v w pos = true) :
    ∃ x y z, I ∅ x y ∧ D.finish x y z = true := by
  induction n generalizing R live left v w pos with
  | zero =>
    obtain rfl := card_eq_zero.mp size
    exact ⟨v,w,pos,init,ok⟩
  | succ n ih =>
    let p := tape pos % 256
    rw [visit,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    have a : left.testBit p = true := by
      have e : (left >>> p) % 2 = 1 := ok.1.2
      simpa only [Nat.testBit_shiftRight,Nat.add_zero] using Nat.mod_two_eq_one_iff_testBit_zero.mp e
    obtain ⟨i,b,r⟩ := (t.free p ok.1.1).mp a
    have e : (live &&& M.col p).testBit i = true := by
      rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨t.active i b,(m.2 i (h.1 i (t.sub b)) _ ok.1.1).mpr r⟩
    obtain ⟨z,o⟩ := branch ok.2 e
    exact ih (t.step m h b) (by rw [card_erase_of_mem b,size]; rfl) (step R t.sub i b v w init) o

end Matrix
end TomarPencil.Uniform.Cover
