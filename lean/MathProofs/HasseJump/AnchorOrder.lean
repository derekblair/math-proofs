import MathProofs.HasseJump.StrictPath

/-! # Building the order of an interval-star query

The three consecutive regions are anchors, interval roots and leaves.
A leaf points to an anchor (dummy) or a root (private predecessor).
Root windows use the anchor count as the sentinel for no upper endpoint.
Invalid references create no arc. Only forward exits are used.
-/

namespace HasseJump.AnchorOrder
open HasseTreedepth Param Relation Finset

abbrev Data := ℕ × List (ℕ × ℕ) × List ℕ

def cutoff (q : Data) := q.1 + q.2.1.length
def size (q : Data) := cutoff q + q.2.2.length
def window (q : Data) (i : ℕ) := q.2.1.getD (i-q.1) (0,0)
def owner (q : Data) (i : ℕ) := q.2.2.getD (i-cutoff q) 0

def arc (q : Data) (i j : ℕ) : Bool :=
  bif decide (i < q.1) then
    (bif decide (j < q.1) then decide (i+1 = j)
     else decide (j < cutoff q) && decide ((window q j).1 = i))
  else
    (bif decide (i < cutoff q) then
      (decide (j < q.1) && decide ((window q i).1 < j)) && decide ((window q i).2 = j)
     else decide (j < cutoff q) && decide (owner q i = j))

def edge (q : Data) (x y : Fin (size q)) := arc q x.val y.val = true

def level (q : Data) (i : ℕ) :=
  if i < q.1 then 2*i+2 else if i < cutoff q then 2*(window q i).1+3 else 1

theorem increasing (q : Data) {i j : ℕ} (a : arc q i j = true) :
    level q i < level q j := by
  by_cases x : i < q.1
  · by_cases y : j < q.1
    · have e : i+1 = j := by simpa [arc,x,y] using a
      rw [level,level,ite_eq_left x,ite_eq_left y]
      omega
    · have e : j < cutoff q ∧ (window q j).1 = i := by simpa [arc,x,y] using a
      rw [level,level,ite_eq_left x,ite_eq_right y,ite_eq_left e.1,e.2]
      omega
  by_cases u : i < cutoff q
  · have e : (j < q.1 ∧ (window q i).1 < j) ∧ (window q i).2 = j := by
      simpa only [arc,decide_eq_false x,decide_eq_true u,Bool.cond_false,Bool.cond_true,
        Bool.and_eq_true,decide_eq_true_eq] using a
    rw [level,level,ite_eq_right x,ite_eq_left u,ite_eq_left e.1.1]
    omega
  · rw [level,level,ite_eq_right x,ite_eq_right u]
    have e : j < cutoff q ∧ owner q i = j := by simpa [arc,x,u] using a
    split_ifs <;> omega

variable (q : Data)

theorem path_level {x y : Fin (size q)} (p : TransGen (edge q) x y) :
    level q x.val < level q y.val := by
  induction p with
  | single a => exact increasing q a
  | tail _ a ih => exact lt_trans ih (increasing q a)

def code := StrictPath.matrix (arc q) (size q)

theorem reach (x y : Fin (size q)) : (code q).rel x y ↔ TransGen (edge q) x y :=
  StrictPath.matrix_rel (arc q) x y

def order : Poset where
  code := code q
  isPoset := by
    change IsStrictOrder _ (code q).rel
    exact { irrefl := fun x h => (lt_irrefl _ (path_level q ((reach q x x).mp h)))
            trans := fun x y z h g =>
              (reach q x z).mpr (((reach q x y).mp h).trans ((reach q y z).mp g)) }

theorem cover_edge {x y : Fin (size q)} (h : Covers (code q).rel x y) : edge q x y := by
  apply gen_of_covers
  exact ⟨(reach q _ _).mp h.1,fun z a b =>
    h.2 z ((reach q _ _).mpr a) ((reach q _ _).mpr b)⟩

/-- Every leaf has at most one outgoing generator. Thus even an indirect
route from that leaf to its owner would have to start at the owner. -/
theorem leaf_cover {x y : Fin (size q)} (hx : cutoff q ≤ x.val) (h : edge q x y) :
    Covers (code q).rel x y := by
  have k : q.1 ≤ cutoff q := Nat.le_add_right _ _
  have a := Nat.not_lt.mpr (k.trans hx)
  have b := Nat.not_lt.mpr hx
  have owner_eq (z : Fin (size q)) (e : edge q x z) : owner q x.val = z.val :=
    (show z.val < cutoff q ∧ owner q x.val = z.val by simpa [edge,arc,a,b] using e).2
  have first {z : Fin (size q)} (p : TransGen (edge q) x z) :
      level q y.val ≤ level q z.val := by
    induction p with
    | single e => exact le_of_eq (congrArg (level q) ((owner_eq y h).symm.trans (owner_eq _ e)))
    | tail _ e ih => exact ih.trans (increasing q e).le
  exact ⟨(reach q _ _).mpr (.single h),fun z p r =>
    (path_level q ((reach q _ _).mp r)).not_ge (first ((reach q _ _).mp p))⟩

theorem residual {x y : Fin (size q)} (hx : q.1 ≤ x.val) (hy : q.1 ≤ y.val) :
    Covers (code q).rel x y ↔ cutoff q ≤ x.val ∧ y.val < cutoff q ∧ owner q x.val = y.val := by
  have a := Nat.not_lt.mpr hx
  have b := Nat.not_lt.mpr hy
  constructor
  · intro h
    have e := cover_edge q h
    by_cases u : x.val < cutoff q
    · simp [edge,arc,a,u,b] at e
    · exact ⟨Nat.le_of_not_lt u,by simpa [edge,arc,a,u] using e⟩
  · rintro ⟨u,h⟩
    apply leaf_cover q u
    simpa [edge,arc,a,Nat.not_lt.mpr u] using h

end HasseJump.AnchorOrder
