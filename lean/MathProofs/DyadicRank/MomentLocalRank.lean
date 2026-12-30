import MathProofs.DyadicRank.MomentLocalProgram
import MathProofs.DyadicRank.MomentObstructionGap

/-! Use the whole incidence and row allowance for exceptional cuts.
Keep the complete binary tree as a separate baseline. -/
noncomputable section
namespace DyadicRank.MomentLocal
open Batch (bits)
open MomentGrid (rankScale scale_pos)
open Route (Input)
variable {n e r p : ℕ}

def quota (n e r p : ℕ) := e*r + (n+1)*rankScale r p

def factor (n e r p : ℕ) :=
  (3+rankScale r p+e*r/(n+1))*stretch (bits n) p

def Fits (o : Order (Fin n)) (N : Input n) (r p : ℕ) :=
  root o N p ≤ 2^depth o + quota n (Arena.entries N) r p

theorem quota_base (n e : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    n+1 ≤ quota n e r p ∧ e ≤ quota n e r p := by
  unfold quota
  exact ⟨(Nat.le_mul_of_pos_right _ (scale_pos hr hp)).trans (Nat.le_add_left _ _),
    (Nat.le_mul_of_pos_right _ hr).trans (Nat.le_add_right _ _)⟩

theorem size_for (o : Order (Fin n)) (N : Input n)
    (h : root o N p ≤ 2^depth o + quota n e r p) :
    (MomentShore.program o N p).size ≤ (n+1)*factor n e r p := by
  let z := e*r
  have hd := Nat.div_add_mod z (n+1)
  have hm : z % (n+1) < n+1 := Nat.mod_lt z (Nat.succ_pos n)
  have hb : root o N p ≤ (n+1)*(3+rankScale r p+z/(n+1)) := by
    refine h.trans ((Nat.add_le_add_right (MomentShore.tree_rows o) _).trans ?_)
    change (n+1)*2+(z+(n+1)*rankScale r p) ≤ _
    rw [Nat.mul_add (n+1) (3+rankScale r p),Nat.mul_add (n+1) 3]
    omega
  exact (program_size o N p).trans ((Nat.mul_le_mul_right _ hb).trans_eq (Nat.mul_assoc _ _ _))

theorem factor_size (o : Order (Fin n)) (N : Input n) (h : Fits o N r p) :
    (MomentShore.program o N p).size ≤ (n+1)*factor n (Arena.entries N) r p :=
  size_for o N h

theorem factor_limit (n e : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    (n+1)*factor n e r p ≤ quota n e r p*(4*stretch (bits n) p) := by
  have hn := (quota_base n e hr hp).1
  have he := Nat.mul_div_le (e*r) (n+1)
  have h : (n+1)*(3+rankScale r p+e*r/(n+1)) ≤ quota n e r p*4 := by
    rw [Nat.mul_add (n+1) (3+rankScale r p),Nat.mul_add (n+1) 3]
    unfold quota at hn ⊢
    omega
  rw [factor,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem power_bits (x j : ℕ) : bits (x^j) ≤ 1+j*bits x := by
  induction j with
  | zero => rw [pow_zero,Nat.zero_mul]; decide
  | succ j ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (MomentWidth.mul_digits ih (le_refl (bits x))).trans_eq (Nat.add_assoc _ _ _)

def digits (h i j p : ℕ) :=
  bits 3 + (1+p*j) + (i+j) + bits (stretch h p)

theorem factor_digits (n e p : ℕ) (hr : 1 ≤ r) :
    bits (factor n e r p) ≤ digits (bits n) (bits e) (bits r) p := by
  have ht := (Batch.bits_mono (MomentObstruction.scale_le hr p)).trans (power_bits r p)
  have he := (Batch.bits_mono (Nat.div_le_self (e*r) (n+1))).trans (Batch.bits_mul e r)
  exact MomentWidth.mul_digits (MomentWidth.sum_digits
    (MomentWidth.sum_digits (le_refl (bits 3)) ht) he) (le_refl (bits (stretch (bits n) p)))

end DyadicRank.MomentLocal
