import MathProofs.DyadicRank.StoredFastGrid

/-! Each block uses only its first d lanes. The remaining lanes of
the power-of-four square and the end of the last block have no preimage. -/
noncomputable section
namespace DyadicRank.StoredNet
open TileGrid (count block lane)
variable {d n : ℕ}

abbrev GridPos (d n : ℕ) := Fin (count n d) × Fin (4^Nat.clog 4 d)

def gridLift (i : Fin d) : Fin (4^Nat.clog 4 d) :=
  Fin.castLE (Nat.le_pow_clog (by decide : 1 < 4) d) i

def gridLoc (hd : 0 < d) (i : Fin n) : GridPos d n :=
  (block hd i,gridLift (lane hd i))

def gridFind (d n : ℕ) (x : GridPos d n) : Option (Fin n) :=
  if h : x.2.val < d ∧ d*x.1.val+x.2.val < n then some ⟨d*x.1.val+x.2.val,h.2⟩
  else none

theorem gridFind_loc (hd : 0 < d) (i : Fin n) :
    gridFind d n (gridLoc hd i) = some i := by
  have h : (gridLoc hd i).2.val < d ∧ d*(gridLoc hd i).1.val+(gridLoc hd i).2.val < n :=
    ⟨Nat.mod_lt _ hd,(Nat.div_add_mod i.val d).trans_lt i.isLt⟩
  rw [gridFind,dite_eq_left h]
  exact congrArg some (Fin.ext (Nat.div_add_mod i.val d))

theorem gridLoc_injective (hd : 0 < d) : Function.Injective (gridLoc (n := n) hd) := by
  intro i j h
  have he := congrArg (gridFind d n) h
  rw [gridFind_loc,gridFind_loc] at he
  exact Option.some.inj he

theorem gridFind_miss (hd : 0 < d) {x : GridPos d n}
    (hx : x ∉ Set.range (gridLoc (n := n) hd)) : gridFind d n x = none := by
  unfold gridFind
  split
  next h =>
    exfalso
    refine hx ⟨⟨d*x.1.val+x.2.val,h.2⟩,Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · change (d*x.1.val+x.2.val)/d = x.1.val
      rw [Nat.mul_add_div hd,Nat.div_eq_of_lt h.1,Nat.add_zero]
    · change (d*x.1.val+x.2.val)%d = x.2.val
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt h.1]
  next => rfl

end DyadicRank.StoredNet
