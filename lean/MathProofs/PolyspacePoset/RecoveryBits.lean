import MathProofs.PolyspacePoset.FastCount
import MathProofs.PolyspacePoset.Divider

/-! The signed stream has a nonnegative scaled result. The restoring
divider recovers the count and returns remainder zero. -/
namespace PolyspacePoset.Volume
open Machine Serial

def precision (n : ℕ) := 4*n + digits n*(n+2) + 1
def recoveryTime (n : ℕ) := divisionTime (precision n) (precision n)

theorem precision_poly : Poly precision :=
  (((Poly.const 4).mul .var).add (digits_poly.mul (Poly.var.add (.const 2)))).add (.const 1)

theorem recovery_poly : Poly recoveryTime :=
  (Poly.const 1).add (precision_poly.mul
    ((((Poly.const 32).mul (precision_poly.add (.const 1))).add (.const 1)).add (.const 12)))

theorem denominator_bits {n h k : ℕ} (hh : h ≤ n) (hk : k ≤ n) :
    2^k * n.factorial^h < 2^precision n := by
  have f : n.factorial ≤ 2^digits n :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^n)).trans (count_bits n).le
  have e := (Nat.pow_le_pow_left f h).trans (Nat.pow_le_pow_right (by positivity) hh)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left (2^k) e)
  rw [← pow_mul,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  unfold precision
  rw [Nat.mul_add]
  omega

variable {α : Type} [DecidableEq α] [PartialOrder α] [DecidableLT α]

def recoverBits (n : ℕ) (ins outs : List (Component α)) : Job (ℕ × ℕ) :=
  let x := ((n.factorial:ℤ) * (route n ins outs).out).natAbs
  let y := 2^outs.length * n.factorial^(ins.flatMap members).toFinset.card
  divide (precision n) y (precision n) x

theorem recovery_bits {xs : List α} (hn : xs.Nodup)
    {ins outs : List (Component α)} (hp : (ins ++ outs).Perm (units xs))
    (ind : Independent outs) :
    let r := recoverBits xs.length ins outs
    r.out = ((extensions xs.toFinset).card,0) ∧
    Within r (recoveryTime xs.length) (recoveryTime xs.length) := by
  let n := xs.length
  let ys := (ins.flatMap members).dedup
  let h := (ins.flatMap members).toFinset.card
  have card : ys.toFinset.card = h := by simp [ys,h]
  have bal : h + mass outs = n := (route_recovery hn hp).1
  have l := mass_eq outs
  rw [(lengths _).1] at l
  have size : ys.toFinset.card ≤ n := by omega
  have k : outs.length ≤ n := by omega
  let x := ((n.factorial:ℤ) * (route n ins outs).out).natAbs
  let y := 2^outs.length * n.factorial^h
  have hx : x < 2^precision n := by
    have a := numerator_bits (xs := ys) (List.nodup_dedup _) (Finset.Subset.refl _) size k
    change ((n.factorial:ℤ) * (timedStream ys ys.toFinset n outs initial).out).natAbs < _
    rw [stream_out]
    exact a
  have hy : y < 2^precision n := denominator_bits (by omega) k
  have pos : 0 < y := by have := Nat.factorial_pos n; unfold y; positivity
  have e : x = (extensions xs.toFinset).card * y := by
    unfold x n
    rw [scaled_exact hn hp ind]
    simp [Int.natAbs_mul,Int.natAbs_pow,y,n,h]
  obtain ⟨g,t⟩ := divide_spec hx hy pos
  have q := (Nat.div_mod_unique pos).mpr (show 0 + y*(extensions xs.toFinset).card = x ∧ 0 < y by
    rw [zero_add,mul_comm]; exact ⟨e.symm,pos⟩)
  exact ⟨g.trans (Prod.ext q.1 q.2),local_within t.le⟩

def serialCount (xs : List α) :=
  let i := select xs
  if i = .A then (run xs).out.1 else
    let d := decomposition xs i
    (recoverBits xs.length d.1 d.2).out.1

theorem serial_plain {xs : List α} (hn : xs.Nodup) :
    serialCount xs = (extensions xs.toFinset).card := by
  unfold serialCount
  dsimp only
  split
  · rw [run_correct]
  · exact congrArg Prod.fst (recovery_bits hn (decomp_perm xs _) (decomp_independent xs _)).1

end PolyspacePoset.Volume
