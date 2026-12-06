module

public import K4D9P.Check

/-!
K4D9P.Cell43.Pat — concrete data for the U-labelling of the (4,3) cell (bridge item B5; Δ = 9 port of K4D10G.Cell43.Pat for phase B1; native, Neon review pending).
Core Lean only. `Fof6`: the non-adjacent pairs of an adjacency pattern of `{0,1,2,3}`; `REPS`: the 11 atlas graphs
(as non-edge lists, the labelling of the jobs); `pattern_bool`: each of the 64 patterns is a relabelling (`S4`) of a rep.
-/

@[expose] public section
namespace K4D9P.Cell43
open K4D9C

/-- the six pairs of `{0,1,2,3}` -/
def UP : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- non-adjacent pairs from an adjacency pattern -/
def Fof6 (bs : List Bool) : List (Nat × Nat) := ((UP.zip bs).filter fun pb => !pb.2).map Prod.fst

def pix : Nat → Nat → Nat
  | 0, 1 => 0 | 1, 0 => 0 | 0, 2 => 1 | 2, 0 => 1 | 0, 3 => 2 | 3, 0 => 2
  | 1, 2 => 3 | 2, 1 => 3 | 1, 3 => 4 | 3, 1 => 4 | 2, 3 => 5 | 3, 2 => 5 | _, _ => 6

theorem gU_bool : ∀ b0 b1 b2 b3 b4 b5 : Bool, ∀ x < 4, ∀ y < 4, x ≠ y →
    isF (Fof6 [b0, b1, b2, b3, b4, b5]) x y = !([b0, b1, b2, b3, b4, b5].getD (pix x y) false) := by decide +kernel

theorem Fdeg_bool : ∀ b0 b1 b2 b3 b4 b5 : Bool, ∀ v < 4, dF (Fof6 [b0, b1, b2, b3, b4, b5]) v =
    ((List.range 4).filter fun w => w != v && isF (Fof6 [b0, b1, b2, b3, b4, b5]) v w).length := by decide +kernel

/-- the 11 graphs on 4 vertices, as non-edge lists F (networkx atlas order, as in the job generator) -/
def REPS : List (List (Nat × Nat)) :=
  [[], [(2, 3)], [(1, 3), (2, 3)], [(0, 1), (2, 3)], [(1, 2), (1, 3), (2, 3)], [(0, 3), (1, 3), (2, 3)], [(0, 1), (0, 3), (1, 2)], [(0, 3), (1, 2), (1, 3), (2, 3)], [(0, 1), (0, 3), (1, 2), (2, 3)], [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3)], [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]]

/-- the 24 permutations of {0,1,2,3} -/
def S4 : List (List Nat) :=
  [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1], [1, 0, 2, 3], [1, 0, 3, 2],
   [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0], [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0],
   [2, 3, 0, 1], [2, 3, 1, 0], [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0]]

def repOK (F : List (Nat × Nat)) (r : Nat) (s : List Nat) : Bool :=
  (REPS.getD r []).length == F.length &&
  (List.range 4).all fun x => (List.range 4).all fun y => isF (REPS.getD r []) x y == isF F (s.getD x 0) (s.getD y 0)

theorem pattern_bool : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    (List.range 11).any fun r => S4.any fun s => repOK (Fof6 [b0, b1, b2, b3, b4, b5]) r s := by decide +kernel

theorem S4_ok : ∀ s ∈ S4, (∀ x < 4, s.getD x 0 < 4) ∧ (∀ x < 4, ∀ y < 4, s.getD x 0 = s.getD y 0 → x = y) := by
  decide +kernel

theorem REPS_Fdeg : ∀ r < 11, ∀ v < 4, dF (REPS.getD r []) v =
    ((List.range 4).filter fun w => w != v && isF (REPS.getD r []) v w).length := by decide +kernel

/-- K5 + K3 on {0..4} ∪ {5,6,7} (the Q-list entry `K5+K3`) -/
def K53 : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (5, 6), (5, 7), (6, 7)]

theorem K53_adj : ∀ a < 8, ∀ b < 8, adjQ K53 a b =
    (a != b && ((decide (a < 5) && decide (b < 5)) || (decide (5 ≤ a) && decide (5 ≤ b)))) := by decide +kernel

theorem K53_lt : ∀ p ∈ K53, p.1 < 8 ∧ p.2 < 8 := by decide +kernel

theorem Fof6_le (bs : List Bool) : (Fof6 bs).length ≤ 6 := by
  unfold Fof6
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_zip]; exact Nat.min_le_left _ _)

end K4D9P.Cell43
end
