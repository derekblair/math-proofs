import OrbitTileData

namespace OrbitTile

def ebit (a b : Nat) : Nat := 2 ^ (27 * min a b + max a b)
def tri (p q r : Nat) : Nat := ebit p q ||| ebit p r ||| ebit q r
def whenTri (g p q r : Nat) : Prop := q < r ∧ tri p q r &&& g = tri p q r

instance (g p q r : Nat) : Decidable (whenTri g p q r) := by
  unfold whenTri
  infer_instance

def options (g : Nat) : Nat → List Nat → List Nat
  | _, [] => [0]
  | 0, _::_ => []
  | i+1, p::ps =>
    ps.flatMap fun q => ps.flatMap fun r =>
      if whenTri g p q r then
        (options g i ((ps.erase q).erase r)).map fun E => E ||| tri p q r
      else []

/-- A legal tiling, written canonically by selecting the part of the current head,
with the remaining two elements of its part in increasing order. -/
inductive Legal (g : Nat) : Nat → List Nat → Nat → Prop where
  | empty (fuel : Nat) : Legal g fuel [] 0
  | step {fuel p q r E : Nat} {ps : List Nat} :
    q ∈ ps → r ∈ ps → whenTri g p q r →
    Legal g fuel ((ps.erase q).erase r) E →
    Legal g (fuel+1) (p::ps) (E ||| tri p q r)

theorem listed {g fuel U E} (h : Legal g fuel U E) :
    E ∈ options g fuel U := by
  induction h with
  | empty fuel =>
    cases fuel <;> simp [options]
  | @step fuel p q r E ps hq hr htr hrest ih =>
    rw [options]
    apply List.mem_flatMap.mpr
    refine ⟨q,hq,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨r,hr,?_⟩
    rw [if_pos htr]
    exact List.mem_map.mpr ⟨E,ih,rfl⟩

def case (i : Fin 36) : TileCase := fixture.getD i.val ⟨[],[],0⟩

def check (c : TileCase) : Bool :=
  let A := options c.graph 3 c.left
  let B := options c.graph 3 c.right
  !A.isEmpty && !B.isEmpty &&
    c.left.length == 9 && c.right.length == 9 &&
    A.all (fun x => B.all fun y => x &&& y != 0)

set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option exponentiation.threshold 1000
theorem data_valid (i : Fin 36) : check (case i) = true := by
  have h : ∀ k : Fin 36, check (case k) = true := by decide
  exact h i

/-- In each of the 36 certificate terminals, every pair of geometrically legal
residual tilings reuses an edge. -/
theorem terminal_conflict (i : Fin 36) (u v : Nat)
    (hu : Legal (case i).graph 3 (case i).left u)
    (hv : Legal (case i).graph 3 (case i).right v) :
    u &&& v ≠ 0 := by
  have h := data_valid i
  unfold check at h
  have k := (Bool.and_eq_true_iff.mp h).2
  rw [List.all_eq_true] at k
  have j := k u (listed hu)
  rw [List.all_eq_true] at j
  simpa using j v (listed hv)

#print axioms listed
#print axioms terminal_conflict
end OrbitTile
