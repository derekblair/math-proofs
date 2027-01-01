import MathProofs.HasseJump.ExpressionCoreDiscovery

/-! # Exactness from forward and backward displacement

Every prefix of the new order contains the old prefix shortened
by the maximum delay. Its remaining entries lie within that delay
plus the maximum advance. Both directions can be charged together.
-/

namespace HasseJump.Clique.Search.Cores
open HasseTreedepth Param Slots.Syntax
open Profiles (width target)
open Exterior (Fast Tapes)

def Shift (xs ys : List ℕ) (delay advance : ℕ) :=
  ∀ x ∈ xs, ys.idxOf x ≤ xs.idxOf x + delay ∧ xs.idxOf x ≤ ys.idxOf x + advance

theorem near_of_shift {xs ys : List ℕ} {b delay advance : ℕ}
    (perm : xs.Perm ys) (move : Shift xs ys delay advance)
    (cost : 2^(min xs.length (delay+advance)) ≤ b) : Near b xs ys := by
  rintro l r rfl
  have len := perm.length_eq
  rw [List.length_append] at len
  refine ⟨l.length-delay,by omega,_,min_le_left _ _,cost,?_,?_⟩
  · intro x hx
    have small := List.mem_toFinset.mp hx
    have m := List.mem_of_mem_take small
    have pos := (List.mem_take_iff_idxOf_lt m).mp small
    have le := (move x m).1
    apply List.mem_toFinset.mpr
    by_contra out
    rw [List.idxOf_append_of_notMem out] at le
    omega
  · intro x hx
    have hit := List.mem_toFinset.mp hx
    have m : x ∈ xs := perm.mem_iff.mpr (List.mem_append_left _ hit)
    have le := (move x m).2
    rw [List.idxOf_append_of_mem hit] at le
    have il := List.idxOf_lt_length_of_mem hit
    have ix := List.idxOf_lt_length_of_mem m
    exact List.mem_toFinset.mpr ((List.mem_take_iff_idxOf_lt m).mpr (by omega))

variable (d : Bool) (e : ℕ) (X : Poset → List ℕ) (p : Poset)

def Close (j : ℕ) :=
  (X p).Perm (List.range p.code.N) ∧
  ∃ t : Term (Fin p.code.N) (Fin j), t.Presents d (target d p) ∧
    ∃ a c, Shift (X p) (Coded.leaves (named t)) a c ∧
      2^(min p.code.N (a+c)) ≤ allowance d e p

theorem close_around {j : ℕ} (h : Close d e X p j) : Around d e X p j := by
  obtain ⟨perm,t,pres,a,c,move,cost⟩ := h
  refine ⟨t,pres,near_of_shift (perm.trans (Exterior.leaf_perm pres).symm) move ?_⟩
  rwa [perm.length_eq,List.length_range]

theorem exact_shift (h : Close d e X p (width d p)) : (search d e X p).1 = width d p :=
  exact_near d e X p (close_around d e X p h)

/-- An equivalent task with slack in the positions, on any promise. -/
def ApproxOrders (M : CostModel) (A : Poset → Prop) :=
  ∃ xs : Poset → List ℕ, Fast M d A xs ∧ ∀ q, A q → Close d e xs q (width d q)

theorem displacement_iff (M : CostModel) (A : Poset → Prop) :
    Tapes M d A id ↔ ApproxOrders d e M A := by
  constructor
  · rintro ⟨w,gen,ok⟩
    have leaves : PTS M fun z : Source => Coded.leaves z.2.2 :=
      PTS.snd.snd'.comp Exterior.pts_leaves
    refine ⟨_,gen.post leaves,fun q hq => ?_⟩
    obtain ⟨j,le,t,pres,eq⟩ := ok q hq
    have same : j = width d q :=
      le_antisymm le (((Profiles.original_spec d q).2.1 j).mp ⟨t,pres⟩)
    subst j
    unfold Close
    simp only [eq]
    refine ⟨Exterior.leaf_perm pres,t,pres,0,0,fun _ _ => ⟨le_rfl,le_rfl⟩,?_⟩
    rw [Nat.add_zero,Nat.min_zero,pow_zero]
    exact Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.pow_pos (Nat.succ_pos _))
  rintro ⟨xs,gen,ok⟩
  exact (near_iff d e M A).mpr ⟨xs,gen,fun q hq =>
    ⟨(ok q hq).1,close_around d e xs q (ok q hq)⟩⟩

end HasseJump.Clique.Search.Cores
