import URMPostorderGraphDegree

/-!
For a fixed candidate and a possible rival, check equality of the
two endpoint profiles at slot deletion. A rival need not respect
either mask. On a simple packet and for a candidate matching,
equal degrees mean a perfect matching on exactly the same endpoints.
This is a comparison of two supplied choices, not an efficient search.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Rival
open URMSeparator Degree
variable {t p w : Nat} {es : List (Row p w)} (f g : Choice p w)

def same : Script.Code p w t → Bool
  | .leaf => true
  | .add _ _ d | .edge _ _ _ d => same d
  | .drop _ i d => same d && decide ((run f d).load i = (run g d).load i)
  | .join l r => same l && same r

def agree : Script.Code p w t → Bool
  | .leaf => true
  | .add _ _ d | .drop _ _ d => agree d
  | .edge e _ _ d => agree d && decide (f e = g e)
  | .join l r => agree l && agree r

def OpenEq (b : Slots.Region) (xs : List (Row p w)) :=
  ∀ x, ¬b x → degree f xs x = degree g xs x

private theorem absent {d : Script.Code p w t} {b v : Slots.Region} {r : Slots.Map t}
    (ok : Slots.Legal names d r b v es) (x : Nat) (miss : ¬v x) :
    degree f es x = 0 := by
  apply Classical.byContradiction
  intro nz
  exact miss (inside ok x nz)

theorem compare {d : Script.Code p w t} {b v : Slots.Region} {r : Slots.Map t}
    (ok : Slots.Legal names d r b v es) : same f g d = true ↔ OpenEq f g b es := by
  induction ok with
  | leaf => exact ⟨fun _ _ _ => rfl,fun _ => rfl⟩
  | add x fresh _ h ih =>
    rw [same,ih]
    constructor
    · exact fun a y outside => a y (fun e => outside (.inr e))
    intro a y outside
    by_cases eq : y = x
    · subst y
      rw [absent f h x fresh,absent g h x fresh]
    exact a y (fun e => e.elim eq outside)
  | drop x live h ih =>
    rw [same,Bool.and_eq_true,ih,decide_eq_true_eq,(exact_run f h).live x live,
      (exact_run g h).live x live]
    constructor
    · rintro ⟨a,eq⟩ y outside
      by_cases e : y = x
      · exact e.symm ▸ eq
      exact a y (fun hy => outside ⟨hy,e⟩)
    · intro a
      exact ⟨fun y miss => a y (fun u => miss u.1),a x (fun u => u.2 rfl)⟩
  | @edge d r b v es e l q h ih =>
    rw [same,ih]
    have zero (pick : Choice p w) (x : Nat) (outside : ¬b x) : degree pick [e] x = 0 := by
      apply Classical.byContradiction
      intro nz
      exact outside (endpoints l q x nz)
    constructor
    · intro a x out
      rw [plus,plus,zero f x out,zero g x out,a x out]
    · intro a x out
      have z := a x out
      rwa [plus,plus,zero f x out,zero g x out,Nat.add_zero,Nat.add_zero] at z
  | @join l q r b v u xs ys cross left right il iq =>
    rw [same,Bool.and_eq_true,il,iq]
    constructor
    · rintro ⟨a,c⟩ x out
      rw [plus,plus,a x out,c x out]
    · intro a
      constructor
      · intro x out
        have z := a x out
        rw [plus,plus] at z
        by_cases h : v x
        · have m : ¬u x := fun hu => out (cross x h hu)
          rw [absent f right x m,absent g right x m] at z
          exact Nat.add_right_cancel z
        rw [absent f left x h,absent g left x h]
      · intro x out
        have z := a x out
        rw [plus,plus] at z
        by_cases h : u x
        · have m : ¬v x := fun hv => out (cross x hv h)
          rw [absent f left x m,absent g left x m] at z
          exact Nat.add_left_cancel z
        rw [absent f right x h,absent g right x h]
  | change _ _ ih => exact ih

theorem equal {d : Script.Code p w t} {b v : Slots.Region} {r : Slots.Map t}
    (ok : Slots.Legal names d r b v es) : agree f g d = true ↔ ∀ e ∈ es, f e = g e := by
  induction ok with
  | leaf => simp [agree]
  | add _ _ _ _ ih | drop _ _ _ ih | change _ _ ih => exact ih
  | edge e _ _ _ ih =>
    rw [agree,Bool.and_eq_true,ih,decide_eq_true_eq]
    simp only [List.forall_mem_append,List.mem_singleton,forall_eq]
  | join _ _ _ l r => rw [agree,Bool.and_eq_true,l,r,List.forall_mem_append]

theorem root (es : List (Row p w)) :
    (same f g (tree es) = true ↔ ∀ x, degree f es x = degree g es x) ∧
    (agree f g (tree es) = true ↔ ∀ e ∈ es, f e = g e) := by
  obtain ⟨_,_,_,_,perm,_⟩ := Build.grouping names es
  have ok := Slots.number_ok names (Build.group names es).2.2
  have eq (pick : Choice p w) (x : Nat) :
      degree pick (Build.group names es).2.2.rows x = degree pick es x :=
    (perm.map fun e => hits (pick e) (names e).1 (names e).2 x).sum_nat
  unfold tree
  constructor
  · simpa [OpenEq,Slots.mem,eq] using compare f g ok
  · simpa only [perm.mem_iff] using equal f g ok

/-- Record form of unique restriction. Test every competing edge
set, including those forbidden as candidates by the input masks. -/
def Restricted (f : Choice p w) (es : List (Row p w)) :=
  Matching f es ∧ ∀ g, (∀ x, degree f es x = degree g es x) → ∀ e ∈ es, f e = g e

theorem certificate (es : List (Row p w)) :
    Restricted f es ↔ (run f (tree es)).ok = true ∧
      ∀ g, same f g (tree es) = true → agree f g (tree es) = true := by
  rw [Restricted,(Degree.root f es).1]
  exact and_congr_right fun _ => forall_congr' fun k =>
    imp_congr (root f k es).1.symm (root f k es).2.symm

end URMBitRun.Graph.Rival

#print axioms URMBitRun.Graph.Rival.compare
#print axioms URMBitRun.Graph.Rival.equal
#print axioms URMBitRun.Graph.Rival.root
#print axioms URMBitRun.Graph.Rival.certificate
