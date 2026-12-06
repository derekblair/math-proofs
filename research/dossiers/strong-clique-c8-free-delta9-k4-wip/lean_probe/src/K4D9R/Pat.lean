module

public import K4D9U3.Box

/-!
K4D9R.Pat — the 8 adjacency patterns of `G[U]` for |U| = 3 (cell (3,4) bridge; NU = 3 port of K4D9P.Cell43.Pat;
native, Neon review pending). Concrete Bool/Nat data only.
-/

@[expose] public section
namespace K4D9R
open K4D9C3

/-- the three pairs of `{0,1,2}` -/
def UP3 : List (Nat × Nat) := [(0, 1), (0, 2), (1, 2)]

/-- non-adjacent pairs from an adjacency pattern -/
def Fof3 (bs : List Bool) : List (Nat × Nat) := ((UP3.zip bs).filter fun pb => !pb.2).map Prod.fst

def pix3 : Nat → Nat → Nat
  | 0, 1 => 0 | 1, 0 => 0 | 0, 2 => 1 | 2, 0 => 1 | 1, 2 => 2 | 2, 1 => 2 | _, _ => 3

theorem gU_bool3 : ∀ b0 b1 b2 : Bool, ∀ x < 3, ∀ y < 3, x ≠ y →
    isF (Fof3 [b0, b1, b2]) x y = !([b0, b1, b2].getD (pix3 x y) false) := by decide +kernel

theorem Fdeg_bool3 : ∀ b0 b1 b2 : Bool, ∀ v < 3, dF (Fof3 [b0, b1, b2]) v =
    ((List.range 3).filter fun w => w != v && isF (Fof3 [b0, b1, b2]) v w).length := by decide +kernel

/-- the 4 graphs on 3 vertices, as non-edge lists F (= REPS3 of the job generator surv3.py) -/
def REPS3 : List (List (Nat × Nat)) := [[], [(0, 1)], [(0, 1), (0, 2)], [(0, 1), (0, 2), (1, 2)]]

/-- the 6 permutations of {0,1,2} -/
def S3 : List (List Nat) := [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

def repOK3 (F : List (Nat × Nat)) (r : Nat) (s : List Nat) : Bool :=
  (REPS3.getD r []).length == F.length &&
  (List.range 3).all fun x => (List.range 3).all fun y => isF (REPS3.getD r []) x y == isF F (s.getD x 0) (s.getD y 0)

theorem pattern_bool3 : ∀ b0 b1 b2 : Bool,
    (List.range 4).any fun r => S3.any fun s => repOK3 (Fof3 [b0, b1, b2]) r s := by decide +kernel

theorem S3_ok : ∀ s ∈ S3, (∀ x < 3, s.getD x 0 < 3) ∧ (∀ x < 3, ∀ y < 3, s.getD x 0 = s.getD y 0 → x = y) := by
  decide +kernel

theorem REPS3_Fdeg : ∀ r < 4, ∀ v < 3, dF (REPS3.getD r []) v =
    ((List.range 3).filter fun w => w != v && isF (REPS3.getD r []) v w).length := by decide +kernel

theorem Fof3_le (bs : List Bool) : (Fof3 bs).length ≤ 3 := by
  unfold Fof3
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_zip]; exact Nat.min_le_left _ _)

theorem REPS3_len : ∀ r < 4, (REPS3.getD r []).length = r := by decide

end K4D9R
end
