import Std.Tactic
namespace ProtectedCuts
-- Only indices with a canonical four-cut are admitted.
theorem canonical_companions {A : Type} (S : A → A → Prop)
    (sep : ∀ u, ¬ S u u)
    (minSide : ∀ u v, ¬ S v u → ∀ x, S u x → S v x)
    {u v : A} (h : ¬ S u v) : ∀ x, S u x ↔ S v x := by
  have hv : ∀ x, S v x → S u x := minSide v u h
  have hu : ¬ S v u := fun z => sep u (hv u z)
  exact fun x => ⟨minSide u v hu x, hv x⟩
theorem distinct_opposite_disjoint {A : Type} (S : A → A → Prop)
    (sep : ∀ u, ¬ S u u)
    (minSide : ∀ u v, ¬ S v u → ∀ x, S u x → S v x)
    {u v w : A} (hne : ¬ (∀ x, S u x ↔ S v x))
    (hw : ¬ S u w) : S v w := by
  classical
  apply Classical.byContradiction
  intro h
  exact hne (fun x => (canonical_companions S sep minSide hw x).trans
      (canonical_companions S sep minSide h x).symm)
def rows : List (Nat × Nat) := [(2,70),(3,60),(4,55),(5,50),(6,40),(7,31),(8,25),(9,20),(10,19)]
def physical (m b : Nat) : Nat :=
  let s := 2*m-3
  2*(2*m-2+9*s+6*(b/4)+2*b)+2
theorem max508 : (rows.map fun (m,b) => physical m b).foldl max 0 = 508 := by decide
#print axioms canonical_companions
#print axioms distinct_opposite_disjoint
#print axioms max508
end ProtectedCuts
