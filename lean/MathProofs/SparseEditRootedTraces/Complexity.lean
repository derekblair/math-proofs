import MathProofs.SparseEditRootedTraces.Screen
import MathProofs.SparseEditRootedTraces.Words

/-! Bit accounting in the indexed record model. A schedule has a front
pass, candidate construction scans and arithmetic rectangles. Charge a
fourth power of the word length per record, allowing quadratic arithmetic
and comparison-based indexing. No VM evaluation cost is used. -/
namespace SparseEdit
open Finset
noncomputable section

def labelBits (n : ℕ) := n.log2 + 1

def scans (d k M : ℕ) := (M+1)*(d+k+1)^3

def unitBits (n d k H J : ℕ) := labelBits n + wordSize (d+k) k H + J

def allowance (d k M P L J : ℕ) :=
  ((L+1)^2 * (M * (factor (d+k) k + probeFactor (d+k))) +
    (P + scans d k M)*(d+1)) * (1 + wordSize (d+k) k L + J)^4

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- P is an upper bound on front-pass visits per label, J allows
additional bits for the search indices. The bill uses the actual visit
count and arithmetic schedule, including the actual probe log. -/
def bill (G : Graph V) (r : V) (H d k M visits J : ℕ) (bs : List (Graph V)) :=
  (work G r H (d+k) bs + (visits + Fintype.card V * scans d k M)*(d+1)) *
    (unitBits (Fintype.card V) d k H J)^4

theorem unit_bound {n d k H L J : ℕ} (hh : H ≤ L * labelBits n) :
    unitBits n d k H J ≤ labelBits n * (1 + wordSize (d+k) k L + J) := by
  have pos : 0 < labelBits n := Nat.succ_pos _
  let a := 2*(d+k)+1
  let b := 2*k*(d+k)+2*(d+k)+4
  change labelBits n + (a*H+b) + J ≤ labelBits n * (1+(a*L+b)+J)
  have h := Nat.add_le_add (Nat.mul_le_mul_left a hh) (Nat.le_mul_of_pos_left b pos)
  exact (Nat.add_le_add (Nat.add_le_add_left h _) (Nat.le_mul_of_pos_left J pos)).trans
    (le_of_eq (by ring))

theorem bill_bound {G : Graph V} {r : V} {H d k M visits P L : ℕ} {bs : List (Graph V)}
    (hc : Certified G r H d k M bs) (hv : visits ≤ Fintype.card V * P)
    (hh : H ≤ L * labelBits (Fintype.card V)) (J : ℕ) :
    bill G r H d k M visits J bs ≤
      Fintype.card V * (labelBits (Fintype.card V))^6 * allowance d k M P L J := by
  let n := Fintype.card V
  let b := labelBits n
  let F := M * (factor (d+k) k + probeFactor (d+k))
  let C := (P + scans d k M)*(d+1)
  let W := 1 + wordSize (d+k) k L + J
  have hpos : 0 < b := Nat.succ_pos _
  have h : H+1 ≤ b*(L+1) := by
    rw [mul_add, mul_one, mul_comm b L]; exact Nat.add_le_add hh hpos
  have hc' : work G r H (d+k) bs ≤ n * b^2 * ((L+1)^2 * F) := by
    apply hc.cost.trans
    apply (Nat.mul_le_mul_right F (Nat.mul_le_mul_left n (Nat.pow_le_pow_left h 2))).trans
    exact le_of_eq (by ring)
  have hp : (visits + n * scans d k M)*(d+1) ≤ n * b^2 * C := by
    apply (Nat.mul_le_mul_right _ (Nat.add_le_add_right hv (n * scans d k M))).trans
    rw [← mul_add, mul_assoc]
    exact Nat.mul_le_mul_right C (Nat.le_mul_of_pos_right n (Nat.pow_pos hpos))
  have hw : unitBits n d k H J ≤ b*W := unit_bound hh
  apply (Nat.mul_le_mul (Nat.add_le_add hc' hp) (Nat.pow_le_pow_left hw 4)).trans
  change _ ≤ n * b^6 * (((L+1)^2*F + C) * W^4)
  exact le_of_eq (by ring)

/-- A discrete exponential eventually dominates every fixed polynomial.
Use the (p+1)-st binomial coefficient inside the powerset. -/
theorem exp_dominates (C p : ℕ) :
    ∃ b₀, ∀ b : ℕ, b₀ ≤ b → C * (b+1)^p < 2^b := by
  let q := p+1
  let A := C*2^p
  refine ⟨2*q + A*q.factorial + 1, ?_⟩
  intro b hb
  let u := b+1-q
  have hu : 0 < u := by unfold u; omega
  have hd : b+1 ≤ 2*u := by unfold u; omega
  have hA : q.factorial * A < u := by rw [mul_comm]; unfold u; omega
  have hchoose : b.choose q ≤ 2^b := by
    let s := range b
    have hsub : s.powersetCard q ⊆ s.powerset :=
      fun _ he => mem_powerset.mpr (mem_powersetCard.mp he).1
    simpa [s,card_powersetCard,card_powerset] using card_le_card hsub
  apply Nat.lt_of_mul_lt_mul_left (a := q.factorial)
  calc
    q.factorial * (C * (b+1)^p) ≤ q.factorial * (C * (2*u)^p) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _))
    _ = (q.factorial*A) * u^p := by unfold A; rw [mul_pow]; ring
    _ < u*u^p := Nat.mul_lt_mul_of_pos_right hA (Nat.pow_pos hu)
    _ = u^q := (pow_succ' u p).symm
    _ ≤ b.descFactorial q := Nat.pow_sub_le_descFactorial _ _
    _ = q.factorial * b.choose q := Nat.descFactorial_eq_factorial_mul_choose _ _
    _ ≤ q.factorial * 2^b := Nat.mul_le_mul_left _ hchoose

/-- Discrete little-o, with an arbitrary integer speedup A. The threshold
is independent of the graph, its labelling, the hidden base and H. -/
theorem subquadratic (C A : ℕ) :
    ∃ N, ∀ n : ℕ, N ≤ n → A * (n * (labelBits n)^6 * C) < n^2 := by
  obtain ⟨b,hb⟩ := exp_dominates (A*C) 6
  refine ⟨2^b, fun n hn => ?_⟩
  have hp : 0 < n := (Nat.pow_pos (by decide : 0 < 2)).trans_le hn
  have ht : b ≤ n.log2 := le_of_not_gt fun h => (Nat.log2_lt hp.ne').mp h |>.not_ge hn
  have hl : 2^n.log2 ≤ n := le_of_not_gt fun h => (lt_irrefl _) ((Nat.log2_lt hp.ne').mpr h)
  have hlt : (A*C)*(labelBits n)^6 < n := (hb n.log2 ht).trans_le hl
  rw [show A * (n * (labelBits n)^6 * C) = n * ((A*C)*(labelBits n)^6) by ring,pow_two]
  exact Nat.mul_lt_mul_of_pos_left hlt hp

end
end SparseEdit
