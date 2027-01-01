import MathProofs.DyadicRank.StoredWalkPlan

/-! A bank sized by the survey suffices, independently of its old
contents. The all-sites run places one signed answer at each role-major
index. Summing the answers of one role also works on an empty graph. -/
noncomputable section
namespace DyadicRank.StoredWalk
open StoredBit Finset
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable (s : Shape) (N : Graph s.n) (z : Pattern.Weight s.p s.n)

def capacity := 7 + 2*((s.p+2)*s.n) +
  6*(partitions s.p).length*(1+(3*s.p+2)*walks N)

theorem direct_pins (hp : 0 < s.p) (he : raw N = s.e) (hN : ∀ x, x ∉ N x)
    (hz : ∀ j, (z j).natAbs ≤ s.M) (b : Bank)
    (hb : capacity s N * s.machine.word ≤ b.size)
    {m : ℕ} (sites : Fin m → Pattern.Role s.p × Fin s.n) (i : Fin m) :
    Pins.read s.radius (s.pinScan m (s.pairs (plan s N z sites) b)) i =
      (Pattern.target N z (sites i), s.machine.word) := by
  apply s.graph_pins _ b N hN z hz sites _ i
  intro q _
  refine ⟨plan_prefix s N z sites hp q, plan_cells s N z sites he q, ?_⟩
  rw [plan_need]
  exact (Nat.mul_le_mul_right _ (need_le s.p N (partitions s.p))).trans hb

def order (p n : ℕ) : Fin ((p+2)*n) ≃ Pattern.Role p × Fin n :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (unnumber p) (Equiv.refl _))

def bank : Bank := Array.replicate (capacity s N * s.machine.word) 0

def output := s.pinScan ((s.p+2)*s.n) (s.pairs (plan s N z (order s.p s.n)) (bank s N))

def answer (j : Pattern.Role s.p × Fin s.n) :=
  (Pins.read s.radius (output s N z) ((order s.p s.n).symm j)).1

theorem answer_eq (hp : 0 < s.p) (he : raw N = s.e) (hN : ∀ x, x ∉ N x)
    (hz : ∀ j, (z j).natAbs ≤ s.M) (j : Pattern.Role s.p × Fin s.n) :
    answer s N z j = Pattern.target N z j := by
  have h := direct_pins s N z hp he hN hz (bank s N) (by simp [bank])
    (order s.p s.n) ((order s.p s.n).symm j)
  rw [Equiv.apply_symm_apply] at h
  exact congrArg Prod.fst h

theorem sum_answers (hp : 0 < s.p) (he : raw N = s.e) (hN : ∀ x, x ∉ N x)
    (hz : ∀ j, (z j).natAbs ≤ s.M) (r : Pattern.Role s.p) :
    ∑ x, answer s N z (r,x) = Raw.mass (Raw.maps (Pattern.edges s.p) N true) z := by
  simp only [answer_eq s N z hp he hN hz, Pattern.target, Raw.pinned, Raw.mass, sum_filter]
  rw [sum_comm]
  simp

end DyadicRank.StoredWalk
