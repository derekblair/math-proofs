import MathProofs.HasseJump.BagPatchPrefix
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Binary tests for distant contacts

Each contact has a reference bit and e further coordinates. A test
must see its own contact and vanish on contacts beyond distance d.
In the cycle-space argument the tests are cuts of components in the
union of the affected cycles. We separate their construction from
the rank argument.
-/

namespace HasseJump.Frontier.Detour.Patch
open Finset

variable {n : ℕ} {G : Fin n → Fin n → Bool} {A S U : Area n} {d e : ℕ}

structure Tests (G : Fin n → Fin n → Bool) (A S : Area n) (e d : ℕ) where
  readout : Fin n → Fin (e+1) → ZMod 2
  signal : Fin n → Fin (e+1) → ZMod 2
  selfHit : ∀ u ∈ rim G A S, ∑ j, readout u j * signal u j = 1
  distant : ∀ u ∈ rim G A S, ∀ v ∈ rim G A S, ¬ Short G A u v d →
    ∑ j, readout u j * signal v j = 0

theorem Tests.packed (t : Tests G A S e d) : Packed G A S (e+1) d := by
  intro C inc far
  let M : Matrix ↥C (Fin (e+1)) (ZMod 2) := Matrix.of fun u j => t.readout u.val j
  let N : Matrix (Fin (e+1)) ↥C (ZMod 2) := Matrix.of fun j v => t.signal v.val j
  have ident : M * N = 1 := by
    apply Matrix.ext
    intro u v
    rw [Matrix.mul_apply,Matrix.one_apply]
    by_cases same : u = v
    · rw [if_pos same]
      subst v
      exact t.selfHit u.val (inc u.property)
    rw [if_neg same]
    exact t.distant _ (inc u.property) _ (inc v.property)
      (far _ u.property _ v.property (fun eq => same (Subtype.ext eq)))
  have le := (Matrix.rank_mul_le_left M N).trans M.rank_le_card_width
  rw [ident,Matrix.rank_one,Fintype.card_coe,Fintype.card_fin] at le
  exact le

/-- The rows of the crossing matrix are indexed by contacts on
one side. Each is represented as a reference row plus a short-cycle
combination and an exceptional part. Tests kill the short-cycle part. -/
structure Trace (G : Fin n → Fin n → Bool) (A S : Area n) (e d : ℕ)
    (I J : Type) [Fintype I] [Fintype J] where
  cut : Matrix (Fin n) I (ZMod 2)
  hit : Matrix I (Fin n) (ZMod 2)
  good : Matrix I J (ZMod 2)
  coeff : Matrix J (Fin n) (ZMod 2)
  other : Matrix I (Fin (e+1)) (ZMod 2)
  code : Matrix (Fin (e+1)) (Fin n) (ZMod 2)
  expansion : hit = good * coeff + other * code
  cancel : cut * good = 0
  inside : ∀ u ∈ rim G A S, (cut * hit) u u = 1
  outside : ∀ u ∈ rim G A S, ∀ v ∈ rim G A S, ¬ Short G A u v d →
    (cut * hit) u v = 0

variable {I J : Type} [Fintype I] [Fintype J]

theorem Trace.factor (t : Trace G A S e d I J) :
    t.cut * t.hit = (t.cut * t.other) * t.code := by
  rw [t.expansion,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,
    t.cancel,Matrix.zero_mul,zero_add]

def Trace.tests (t : Trace G A S e d I J) : Tests G A S e d where
  readout u j := (t.cut * t.other) u j
  signal v j := t.code j v
  selfHit u mu := by
    have hit := t.inside u mu
    rw [t.factor,Matrix.mul_apply] at hit
    exact hit
  distant u mu v mv far := by
    have hit := t.outside u mu v mv far
    rw [t.factor,Matrix.mul_apply] at hit
    exact hit

def RankBound (G : Fin n → Fin n → Bool) (k e d : ℕ) (U : Area n) :=
  ∀ S, Minimal G U S → S.card ≤ k →
    ∀ a ∈ U \ S, (∀ x ∈ S, Link G (U \ S) a x) →
      Nonempty (Tests (induced G U) (sideOf G U S a) S e d)

theorem RankBound.packing {k : ℕ} (h : RankBound G k e d U) :
    Packing G k (e+1) d U := by
  intro S m small
  have sep := m
  obtain ⟨_,a,ma,b,mb,diff,no,full⟩ := m
  obtain ⟨left⟩ := h S sep small a ma (fun x hx => (full x hx).1)
  obtain ⟨right⟩ := h S sep small b mb (fun x hx => (full x hx).2)
  exact ⟨a,ma,b,mb,diff,no,full,left.packed,right.packed⟩

end HasseJump.Frontier.Detour.Patch
