import MathProofs.HasseTreedepth.Extensions
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Residues modulo `p`

* `choose_stick_mod`: `C(p - 1 + p j, p) ≡ j (mod p)` (Lucas).
* `extCount_blocks_mod`: a stick of `p - 1` elements and `w` separated blocks of `p` elements
  each have `w! · ∏ e(block) · e(stick)` extensions modulo `p`.
* `sum_split_mod`: a weighted sum over admissible sets in which every non-designated set has
  count divisible by `p`.
-/

namespace HasseTreedepth

open Finset

/-- One base-`p` digit: `C(p - 1 + p j, p) ≡ j (mod p)`. -/
theorem choose_stick_mod {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (((p - 1 + p * j).choose p : ℕ) : ZMod p) = j := by
  have := Fact.mk hp
  have hpos := hp.pos
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p - 1 + p * j) (k := p)
    (p := p)
  have h1 : (p - 1 + p * j) % p = p - 1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h2 : (p - 1 + p * j) / p = j := by
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), zero_add]
  rw [h1, h2, Nat.mod_self, Nat.div_self hpos, Nat.choose_zero_right, Nat.choose_one_right,
    one_mul] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h

theorem factorial_ne_zero_mod {p n : ℕ} (hp : p.Prime) (hn : n < p) :
    ((n.factorial : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
  omega

theorem natCast_ne_zero_mod {p n : ℕ} (hn0 : 0 < n) (hn : n < p) : ((n : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact absurd (Nat.le_of_dvd hn0 h) (by omega)

section Blocks

variable {X : Type*} [DecidableEq X] {lt : X → X → Prop}

/-- Interleaving a stick of `p - 1` elements with `|T|` separated blocks of `p` elements. -/
theorem extCount_blocks_mod [Std.Irrefl lt] {p : ℕ} (hp : p.Prime) {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (C : ι → Finset X) (Q : Finset X) (hQ : Q.card = p - 1)
    (hC : ∀ t ∈ T, (C t).card = p)
    (hdisj : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → Disjoint (C t) (C t'))
    (hQd : ∀ t ∈ T, Disjoint (C t) Q)
    (hsep : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → Separated lt (C t) (C t'))
    (hQs : ∀ t ∈ T, Separated lt (C t) Q) :
    ((extCount lt (T.biUnion C ∪ Q) : ℕ) : ZMod p) =
      ((T.card.factorial : ℕ) : ZMod p) * (∏ t ∈ T, ((extCount lt (C t) : ℕ) : ZMod p)) *
        ((extCount lt Q : ℕ) : ZMod p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert t T ht ih =>
    have ih' := ih (fun u hu => hC u (Finset.mem_insert_of_mem hu))
      (fun u hu u' hu' => hdisj u (Finset.mem_insert_of_mem hu) u' (Finset.mem_insert_of_mem hu'))
      (fun u hu => hQd u (Finset.mem_insert_of_mem hu))
      (fun u hu u' hu' => hsep u (Finset.mem_insert_of_mem hu) u' (Finset.mem_insert_of_mem hu'))
      (fun u hu => hQs u (Finset.mem_insert_of_mem hu))
    have htT : t ∈ insert t T := Finset.mem_insert_self t T
    have hBd : Disjoint (C t) (T.biUnion C ∪ Q) := by
      rw [Finset.disjoint_union_right, Finset.disjoint_biUnion_right]
      exact ⟨fun u hu => hdisj t htT u (Finset.mem_insert_of_mem hu) (fun h => ht (h ▸ hu)),
        hQd t htT⟩
    have hBs : Separated lt (C t) (T.biUnion C ∪ Q) := by
      intro a ha b hb
      rcases Finset.mem_union.1 hb with hb | hb
      · obtain ⟨u, hu, hbu⟩ := Finset.mem_biUnion.1 hb
        exact hsep t htT u (Finset.mem_insert_of_mem hu) (fun h => ht (h ▸ hu)) a ha b hbu
      · exact hQs t htT a ha b hb
    have hcard : (T.biUnion C ∪ Q).card = T.card * p + (p - 1) := by
      rw [Finset.card_union_of_disjoint, Finset.card_biUnion, hQ]
      · rw [Finset.sum_congr rfl (fun u hu => hC u (Finset.mem_insert_of_mem hu)),
          Finset.sum_const, smul_eq_mul]
      · exact fun u hu u' hu' hne =>
          hdisj u (Finset.mem_insert_of_mem hu) u' (Finset.mem_insert_of_mem hu') hne
      · rw [Finset.disjoint_biUnion_left]
        exact fun u hu => hQd u (Finset.mem_insert_of_mem hu)
    rw [Finset.biUnion_insert, Finset.union_assoc, extCount_union_of_separated hBd hBs, hcard,
      hC t htT, Nat.cast_mul, Nat.cast_mul, ih', Finset.prod_insert ht,
      Finset.card_insert_of_notMem ht, Nat.factorial_succ, Nat.cast_mul,
      show p + (T.card * p + (p - 1)) = p - 1 + p * (T.card + 1) by ring,
      choose_stick_mod hp]
    push_cast
    ring

end Blocks

/-- A weighted sum over admissible sets, when every set outside the designated family `φ '' I`
has count divisible by `p` and every designated set has the same residue `c`. -/
theorem sum_split_mod {α ι : Type*} [DecidableEq α] {p : ℕ} (Ps : Finset α) (I : Finset ι)
    (φ : ι → α) (hφ : ∀ i ∈ I, φ i ∈ Ps) (hinj : ∀ i ∈ I, ∀ j ∈ I, φ i = φ j → i = j)
    (f : α → ℕ) (Y : α → ZMod p) (c : ZMod p) (hgood : ∀ i ∈ I, ((f (φ i) : ℕ) : ZMod p) = c)
    (hbad : ∀ P ∈ Ps, (∀ i ∈ I, φ i ≠ P) → p ∣ f P) :
    ∑ P ∈ Ps, ((f P : ℕ) : ZMod p) * Y P = c * ∑ i ∈ I, Y (φ i) := by
  rw [← Finset.sum_subset (s₁ := I.image φ) (fun P hP => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hP
      exact hφ i hi) (fun P hP hPn => by
      rw [(ZMod.natCast_eq_zero_iff _ _).2 (hbad P hP (fun i hi h => hPn (h ▸
        Finset.mem_image_of_mem φ hi))), zero_mul]),
    Finset.sum_image hinj, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [hgood i hi]

end HasseTreedepth
