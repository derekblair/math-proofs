import MathProofs.DyadicRank.StoredBodyPrice
import MathProofs.DyadicRank.StoredBodyFile
import MathProofs.DyadicRank.StoredBodyScanPrice

/-! Keep the input, controller and shared reconstruction on their own
rates. The visit and field counts are allowances. They do not measure
the cost of evaluating list functions in the proof assistant. -/
noncomputable section
namespace DyadicRank.StoredBody
open StoredBit
open StoredWalk (raw walks extent visits setup)
variable (s : Shape) (N : Pattern.Host s.n) (a : Fin s.n) (z : Pattern.Weight s.p s.n)

def controllerFee (p n : ℕ) :=
  (partitions p).length*((p+6)*((p+2)*n) + (2*p+2))

def round := (s.p+2)*s.n + service s.p N + controllerFee s.p s.n

def coefficient (p : ℕ) :=
  1 + (1+6*p.factorial)*(17+12*p) + (2+2*p.factorial) + p.factorial*(3*p+8)

theorem round_le : round s N ≤ coefficient s.p * extent s N := by
  let d := extent s N
  have hm : (s.p+2)*s.n ≤ d := by unfold d extent; omega
  have hw : walks N ≤ d := by unfold d extent; omega
  have hd : 1 ≤ d := by unfold d extent; omega
  have hc : cells s.p N ≤ (17+12*s.p)*d := by
    have hg := (size_le s.p N).trans (Nat.mul_le_mul_left _ hw)
    have h₀ : first s.p s.n ≤ 5*d := by
      unfold first width
      rw [Nat.mul_left_comm (s.p+2) 2]
      omega
    exact (Nat.add_le_add h₀ (Nat.mul_le_mul_left 6 hg)).trans_eq (by ring)
  have ht : copies s.p s.n ≤ (2+2*s.p.factorial)*d := by
    exact (Nat.add_le_add (Nat.add_le_add hm hd)
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (partitions_le _) hm))).trans_eq (by ring)
  have hs := (service_le s.p N).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ hc) ht)
  have hu : controllerFee s.p s.n ≤ s.p.factorial*((3*s.p+8)*d) := by
    apply Nat.mul_le_mul (partitions_le _)
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ hm)
      (Nat.le_mul_of_pos_right (2*s.p+2) hd)).trans_eq (by ring)
  exact (Nat.add_le_add (Nat.add_le_add hm hs) hu).trans_eq (by unfold coefficient d; ring)

def coarse := setup N + 2*(s.n+raw N) + visits N s.p + size s.p N + s.count*round s N

theorem coarse_le :
    coarse s N ≤ (44+8*s.p+coefficient s.p)*extent s N*s.precision := by
  let d := extent s N
  have hw : walks N ≤ d := by unfold d extent; omega
  have h₀ : setup N + 2*(s.n+raw N) ≤ 21*d := by
    have := StoredWalk.setup_le N
    unfold d extent
    omega
  have h₁ : visits N s.p ≤ (21+6*s.p)*d := by
    have h : 3*s.n + 3*StoredWalk.arcs N + 4 ≤ 10*d := by
      have := StoredWalk.arcs_le N
      unfold d extent
      omega
    exact (StoredWalk.visits_le N (le_refl s.p)).trans ((Nat.add_le_add h
      (Nat.mul_le_mul_left (11+6*s.p) hw)).trans_eq (by ring))
  have h₂ := (size_le s.p N).trans (Nat.mul_le_mul_left _ hw)
  have ha := (Nat.add_le_add (Nat.add_le_add h₀ h₁) h₂).trans
    (Nat.le_mul_of_pos_right _ s.precision_pos)
  exact (Nat.add_le_add ha (Nat.mul_le_mul (StoredWalk.count_prec s)
    (round_le s N))).trans_eq (by unfold d; ring)

def fine := (PrimeTable.find 2 s.count).2 + scanPrice s ((s.p+2)*s.n+1)
  (feed (family s N a) z (allocate s (walks N)) (bits s (walks N)))

theorem fine_le : fine s N a z ≤ 132*extent s N*s.precision^4 := by
  have h₁ : (PrimeTable.find 2 s.count).2 ≤ 68*extent s N*s.precision^4 := by
    have hu : s.unitSize ≤ s.precision := by unfold Shape.precision; omega
    exact s.mark_columns.trans (Nat.mul_le_mul
      (Nat.le_mul_of_pos_right _ (by unfold extent; omega)) (Nat.pow_le_pow_left hu _))
  have hm : (s.p+2)*s.n+1+1 ≤ 2*extent s N := by unfold extent; omega
  exact (Nat.add_le_add h₁ ((scanPrice_le s _ _).trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 32 hm)))).trans_eq (by ring)

def priced := coarse s N*s.tariff + fine s N a z*StoredWalk.smallRate s

def constant (p : ℕ) := 600*(44+8*p+coefficient p)+1848

theorem log_bound : priced s N a z ≤
    (constant s.p*(16*Shape.heapFactor s.p)^8)*extent s N*s.logSize^8 := by
  have h₁ := Nat.mul_le_mul (coarse_le s N) (StoredWalk.tariff_prec s)
  have h₂ : fine s N a z*StoredWalk.smallRate s ≤ 1848*extent s N*s.precision^7 :=
    (Nat.mul_le_mul (fine_le s N a z) (StoredWalk.smallRate_le s)).trans_eq (by ring)
  have h₃ := h₂.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right s.precision_pos (show 7 ≤ 8 by decide)))
  refine (Nat.add_le_add h₁ h₃).trans_eq ?_
  unfold constant Shape.precision Shape.unitSize
  ring

end DyadicRank.StoredBody
