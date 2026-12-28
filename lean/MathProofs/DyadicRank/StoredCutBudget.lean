import MathProofs.DyadicRank.StoredCutLoad
import MathProofs.DyadicRank.StoredCutProgram
import MathProofs.DyadicRank.MomentLocalRank

/-! Keep the rank dependence out of the coefficient. The first
condition pays for the source and target incidences. The second
can use either the exact sum of local volumes or its global bound. -/
noncomputable section
namespace DyadicRank.StoredCut
open Finset
open WordSieve (bits)
open MomentLocal (quota)
variable {n p M b r Q : ℕ} {N : Fin n → List (Fin n)}

def rows (d p b : ℕ) := 4*d*p*(d+2)*unit (4*b+1) (grow p 0)
def leafRate (d p b : ℕ) := rows d p b + stretch d p*(4*p+10)
def coefficient (d p b : ℕ) := (leafRate d p b+1)*multiplier p+2

def mass (o : Order (Fin n)) (N : Fin n → List (Fin n)) (p : ℕ) :=
  load N p (depth o) o.vertices 0

def room (o : Order (Fin n)) (N : Fin n → List (Fin n)) (p r Q : ℕ) :=
  (n+2*Arena.entries N)*r ≤ 2*Q ∧ mass o N p ≤ Q*stretch (depth o) p

theorem row_bound (d : ℕ) (h : (n+2*Arena.entries N)*r ≤ 2*Q) :
    2*d*(∑ x, price N (4*b+1) (grow p 0) x)*(p*((d+2)*r)) ≤ Q*rows d p b := by
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (price_total N _ _))).trans ?_
  calc
    _ = (n+2*Arena.entries N)*r*(2*d*p*(d+2)*unit (4*b+1) (grow p 0)) := by ring
    _ ≤ 2*Q*(2*d*p*(d+2)*unit (4*b+1) (grow p 0)) := Nat.mul_le_mul_right _ h
    _ = _ := by unfold rows; ring

theorem key_bound (o : Order (Fin n)) (hr : 1 ≤ r)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) (hc : room o N p r Q) :
    allowance o N b p ≤ Q*leafRate (depth o) p b := by
  have hd : 0+(depth o+1)*r+1 ≤ (depth o+2)*r := by rw [Nat.succ_mul (depth o+1)]; omega
  have hx := spend_bound (p := p) (price N (4*b+1) (grow p 0)) _ _ o.nodup ha hd
  rw [o.covers] at hx
  exact hx.trans ((Nat.add_le_add (row_bound _ hc.1) (Nat.mul_le_mul_right _ hc.2)).trans_eq
    (by unfold leafRate; ring))

theorem program_bound (o : Order (Fin n)) (hr : 1 ≤ r)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) (hc : room o N p r Q)
    (hq : 1 ≤ Q) :
    lengthBound o N M p ≤ Q*coefficient (depth o) p (bits n M p) := by
  have he := Nat.add_le_add (key_bound (b := bits n M p) o hr ha hc) hq
  exact (Nat.add_le_add (Nat.mul_le_mul_right (multiplier p) he)
    (Nat.le_mul_of_pos_left 2 hq)).trans_eq (by unfold coefficient; ring)

def budget (n e r p : ℕ) := e*r + (n+1)*volume n p r

theorem room_of_volume (o : Order (Fin n)) (hr : 1 ≤ r)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hv : budget n (Arena.entries N) r p ≤ Q) (hp : 1 ≤ p) :
    n+1 ≤ Q ∧ room o N p r Q := by
  have h : r ≤ volume n p r :=
    le_min ((pow_one _).symm.le.trans (Nat.pow_le_pow_right hr hp))
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
  have hx := Nat.mul_le_mul_left (n+1) h
  have hy := Nat.le_mul_of_pos_right (n+1) hr
  unfold budget at hv
  have he := (load_root (p := p) o ha hr).trans
    (Nat.mul_le_mul_right _ (show (n+1)*volume n p r ≤ Q by omega))
  simp only [Nat.succ_mul n] at hx hy hv
  refine ⟨by omega,?_,he⟩
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

theorem room_fast (o : Order (Fin n)) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (h : mass o N p ≤ quota n (Arena.entries N) r p*stretch (depth o) p) :
    room o N p r (quota n (Arena.entries N) r p) := by
  have hu : r ≤ MomentGrid.rankScale r p :=
    (show r ≤ r^2 by rw [sq]; exact Nat.le_mul_of_pos_right _ hr).trans
      (MomentGrid.square_le_scale hr hp)
  have hx := Nat.mul_le_mul_left n hu
  refine ⟨?_,h⟩
  unfold quota
  rw [Nat.add_mul,Nat.mul_assoc,Nat.succ_mul n]
  omega

end DyadicRank.StoredCut
