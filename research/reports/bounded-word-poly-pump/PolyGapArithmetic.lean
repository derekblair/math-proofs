import Mathlib

namespace PolyGapArithmetic
open Finset

/-- Common-state layers of a labelled path product may be concatenated:
    every heavy layer contributes at least a factor of two. -/
theorem layers_lower {ι : Type*} [DecidableEq ι] (s h : Finset ι)
    (a : ι → ℕ) (hsub : h ⊆ s) (hpos : ∀ i ∈ s, 1 ≤ a i)
    (hheavy : ∀ i ∈ h, 2 ≤ a i) :
    2 ^ h.card ≤ ∏ i ∈ s, a i := by
  classical
  calc
    _ = ∏ i ∈ h, (2:ℕ) := by simp
    _ ≤ ∏ i ∈ h, a i :=
      Finset.prod_le_prod (fun i hi => hheavy i hi)
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun i hi _ => hpos i hi)

/-- Exact greedy-record accounting: run fibers cannot exceed d^k at
    a k-cut record, and the full record range has the stated bound. -/
theorem record_count {ι : Type*} (s : Finset ι) (mult : ι → ℕ) (cuts : ι → ℕ) (d : ℕ)
    (hf : ∀ i ∈ s, mult i ≤ d ^ cuts i) :
    (∑ i ∈ s, mult i) ≤ ∑ i ∈ s, d ^ cuts i :=
  Finset.sum_le_sum hf

/-- A representative of an attained residue permits every larger length
    of that residue by inserting copies of one fixed nonempty period. -/
theorem residue_progression (len base period : ℕ) (hle : base ≤ len)
    (hres : len % period = base % period) :
    ∃ k, len = base + k * period := by
  refine ⟨len / period - base / period, ?_⟩
  have H : base / period ≤ len / period := Nat.div_le_div_right hle
  have L := Nat.mod_add_div len period
  have B := Nat.mod_add_div base period
  rw [Nat.sub_mul]
  have Hp := Nat.mul_le_mul_right period H
  simp only [Nat.mul_comm period] at L B
  omega

#print axioms layers_lower
#print axioms record_count
#print axioms residue_progression
end PolyGapArithmetic

namespace PolyGapArithmetic

/-- Fix the endpoints and the letters of one completed greedy chunk.
    Legal prefixes may be arbitrary, but the greedy rule forces uniqueness
    until the last step. Prefix ending states therefore index the fiber. -/
theorem greedy_chunk_fiber {Q : Type*} [Fintype Q] (n : ℕ) (terminal : Q)
    (legal : (Fin (n+1) → Q) → Prop)
    (runs : Finset (Fin (n+2) → Q))
    (hterm : ∀ f ∈ runs, f (Fin.last (n+1)) = terminal)
    (hprefix : ∀ f ∈ runs, legal (fun i => f i.castSucc))
    (huniq : ∀ f ∈ runs, ∀ g, legal g →
      g (Fin.last n) = f (Fin.last n).castSucc → ∀ i, g i = f i.castSucc) :
    runs.card ≤ Fintype.card Q := by
  classical
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective
    (fun u : ↥runs => (u : Fin (n+2) → Q) (Fin.last n).castSucc)
  intro u v h
  apply Subtype.ext
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact (hterm _ u.property).trans (hterm _ v.property).symm
  · exact (huniq _ u.property _ (hprefix _ v.property) h.symm j).symm

#print axioms greedy_chunk_fiber
end PolyGapArithmetic
