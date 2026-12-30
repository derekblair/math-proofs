import MathProofs.DyadicRank.MomentChoiceWalk

/-! Keep the keyed charge bound also on a refusal. In this branch
the local mass is smaller than the number of walks. -/
noncomputable section
namespace DyadicRank.MomentChoice
open Batch (bits)
open MomentLocal (root stretch)
open MomentWire (Cells port need prepare)
open MomentReuse (Answer run capacity)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p g : ℕ}

theorem key_spec (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hl : (MomentShore.program o N p).size ≤ (n+1)*g) (s : Cells) :
    let y := run o N M w s
    (capacity o N M p ≤ s.length → Answer N M w s (need o N M p) y.1) ∧
      y.2 ≤ MomentWire.price n (Arena.entries N) (bits n) g (bits M) p := by
  by_cases hs : capacity o N M p ≤ s.length
  · obtain ⟨he,hc⟩ := MomentReuse.run_spec o N hn M w hm hw hl hs
    exact ⟨fun _ => he,(Nat.le_add_right _ _).trans hc⟩
  refine ⟨fun h => (hs h).elim,?_⟩
  have he := MomentWire.length_eq o N p
  have hx := (MomentKey.length_eq o N p).le.trans hl
  have hf := MomentWire.preparation o N M p hx
  have hu := MomentWire.passes_le M p (K := MomentWire.cap o N p)
    (min_le_right _ _) (he.le.trans hx)
  rw [MomentReuse.refused o N M w s (lt_of_not_ge hs)]
  refine le_trans ?_ (Nat.add_le_add hf hu)
  unfold MomentWire.passes
  unfold capacity need at hs
  omega

def perRow (n p z : ℕ) := (1+z/(n+1))*stretch (bits n) p

theorem perRow_size (o : Order (Fin n)) (N : Input n) (p : ℕ) :
    (MomentShore.program o N p).size ≤ (n+1)*perRow n p (root o N p) := by
  let z := root o N p
  have ha := Nat.div_add_mod z (n+1)
  have hb : z % (n+1) < n+1 := Nat.mod_lt z (Nat.succ_pos n)
  have hc : z ≤ (n+1)*(1+z/(n+1)) := by rw [Nat.mul_add,Nat.mul_one]; omega
  exact (MomentLocal.program_size o N p).trans
    ((Nat.mul_le_mul_right _ hc).trans_eq (Nat.mul_assoc _ _ _))

theorem perRow_le (n p z : ℕ) : (n+1)*perRow n p z ≤ (n+1+z)*stretch (bits n) p := by
  rw [perRow,← Nat.mul_assoc,Nat.mul_add,Nat.mul_one]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_div_le _ _) _)

def keyDigits (h p : ℕ) := bits 1 + 3*h + bits (stretch h p)

theorem perRow_digits {z : ℕ} (N : Input n) (hz : z ≤ walks N) (p : ℕ) :
    bits (perRow n p z) ≤ keyDigits (bits n) p :=
  MomentWidth.mul_digits (MomentWidth.sum_digits (le_refl (bits 1))
    ((Batch.bits_mono ((Nat.div_le_self z (n+1)).trans hz)).trans (walks_digits N)))
      (le_refl (bits (stretch (bits n) p)))

end DyadicRank.MomentChoice
