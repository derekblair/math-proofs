import MathProofs.PrototypeMotifs.Recovery
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs

/-! Raw-list charges. The length test can discard a long second list
without reading it. The packing pass and the assignment pass are both
charged, including comparisons after a representative cap is exceeded. -/
namespace PrototypeMotifs.Host
open Finset
variable {V : Type} [LinearOrder V] (G : Host V) (k r : ℕ)

def scan (x y : V) := if (G.adj y).card ≤ (G.adj x).card + 2*r then
    (G.adj x).card + (G.adj y).card + 1 else 1

def probes (x : V) (s : Finset V) := ∑ y ∈ s, G.scan r x y

def packing : List V → ℕ
  | [] => 0
  | x::xs => G.probes r x (G.pack k r xs) + packing xs

def rate (k r : ℕ) := (2*r+2)*(k+1)

omit [LinearOrder V] in
theorem scan_le (x y : V) : G.scan r x y ≤ ((G.adj x).card+1)*(2*r+2) := by
  unfold scan
  split <;> nlinarith

omit [LinearOrder V] in
theorem probes_le (x : V) {s : Finset V} (h : s.card ≤ k+1) :
    G.probes r x s ≤ ((G.adj x).card+1)*rate k r := by
  have t := sum_le_sum (s := s) fun y _ => G.scan_le r x y
  rw [sum_const,smul_eq_mul,mul_comm,mul_assoc] at t
  exact t.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h))

theorem packing_le (xs : List V) (d : xs.Nodup) :
    G.packing k r xs ≤ ∑ x ∈ xs.toFinset, ((G.adj x).card+1)*rate k r := by
  induction xs with
  | nil => simp [packing]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    rw [packing,List.toFinset_cons,sum_insert (by simpa using a)]
    exact Nat.add_le_add (G.probes_le k r _ (G.packed k r _).cap) (ih b)

variable [Fintype V]

def volume := ∑ x, (G.adj x).card
def input := Fintype.card V + G.volume + 1

def raw (b : Bool) :=
  G.input + G.packing k r ((G.shore b).sort (· ≤ ·)) +
    ∑ x, (G.probes r x (G.reps k r b) + G.scan r x (G.rep k r b x))

def rawCap (k r : ℕ) := 1 + rate k r + (rate k r + (2*r+2))

theorem raw_le (b : Bool) : G.raw k r b ≤ G.input * rawCap k r := by
  have all (c : ℕ) : ∑ x, ((G.adj x).card+1)*c ≤ G.input*c := by
    rw [← sum_mul,sum_add_distrib]
    apply Nat.mul_le_mul_right
    simp [input,volume,add_comm]
  have t := G.packing_le k r ((G.shore b).sort (· ≤ ·)) (sort_nodup _ _)
  unfold raw rawCap
  rw [Nat.mul_add,Nat.mul_add,mul_one]
  refine Nat.add_le_add (Nat.add_le_add le_rfl (t.trans
    ((sum_le_sum_of_subset (subset_univ _)).trans (all _)))) ?_
  refine le_trans (sum_le_sum (fun x _ => Nat.add_le_add
    (G.probes_le k r x (G.packed k r _).cap) (G.scan_le r x _))) ?_
  rw [sum_add_distrib,Nat.mul_add]
  exact Nat.add_le_add (all _) (all _)

end PrototypeMotifs.Host
