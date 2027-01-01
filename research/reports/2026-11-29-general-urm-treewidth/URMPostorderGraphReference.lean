import URMPostorderGraphRival

/-!
An exhaustive reference for the signed optimum on the numbered tree.
The masks restrict the candidate only. Rivals range over all subfiles.
The same predicate selects equal records together. Repeated subfiles
do not affect the maximum, but would affect a count.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Reference
open Degree Rival
variable {p w t : Nat} {es : List (Row p w)} {f g : Choice p w}

def subfiles {α : Type} : List α → List (List α)
  | [] => [[]]
  | e :: rest =>
    let xs := subfiles rest
    xs ++ xs.map (e :: ·)

theorem size {α : Type} (xs : List α) : (subfiles xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rw [subfiles,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

def choose (xs : List (Row p w)) : Choice p w := fun e => decide (e ∈ xs)

theorem cover (f : Choice p w) (es : List (Row p w)) :
    es.filter f ∈ subfiles es ∧ ∀ e ∈ es, choose (es.filter f) e = f e := by
  constructor
  · induction es with
    | nil => exact List.mem_cons_self
    | cons e es ih =>
      rw [subfiles,List.filter_cons]
      split
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
      · exact List.mem_append_left _ ih
  · intro e m
    simp [choose,List.mem_filter,m]

private theorem counts (eq : ∀ e ∈ es, f e = g e) (x : Nat) :
    degree f es x = degree g es x := by
  unfold degree
  apply congrArg List.sum
  apply List.map_congr_left
  intro e h
  rw [eq e h]

theorem transfer (eq : ∀ e ∈ es, f e = g e) (h : Restricted f es) :
    Restricted g es ∧ score g es = score f es := by
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro e m
    rw [← eq e m]
    exact h.1.1 e m
  · intro x
    rw [← counts eq x]
    exact h.1.2 x
  · intro k sameProfile e m
    rw [← eq e m]
    exact h.2 k (fun x => (counts eq x).trans (sameProfile x)) e m
  · unfold score
    apply congrArg List.sum
    apply List.map_congr_left
    intro e m
    rw [eq e m]

def accepts (d : Script.Code p w t) (pool : List (List (Row p w))) (f : Choice p w) :=
  (run f d).ok && pool.all fun ys =>
    if same f (choose ys) d then agree f (choose ys) d else true

theorem test (es : List (Row p w)) (f : Choice p w) :
    accepts (tree es) (subfiles es) f = true ↔ Restricted f es := by
  rw [certificate,accepts,Bool.and_eq_true,List.all_eq_true]
  apply and_congr_right
  intro _
  constructor
  · intro all g sameProfile
    obtain ⟨m,eq⟩ := cover g es
    have pass := all _ m
    have same' := (Rival.root f (choose (es.filter g)) es).1.mpr
      (fun x => ((Rival.root f g es).1.mp sameProfile x).trans (counts eq x).symm)
    rw [ite_eq_left same'] at pass
    apply (Rival.root f g es).2.mpr
    intro e he
    exact ((Rival.root f _ es).2.mp pass e he).trans (eq e he)
  · intro unique ys _
    split
    · exact unique _ (by assumption)
    · rfl

def values (es : List (Row p w)) : List Int :=
  let d := tree es
  let pool := subfiles es
  (pool.filter fun xs => accepts d pool (choose xs)).map fun xs => (run (choose xs) d).total

theorem member (es : List (Row p w)) (z : Int) :
    z ∈ values es ↔ ∃ f, Restricted f es ∧ score f es = z := by
  simp only [values,List.mem_map,List.mem_filter,test]
  constructor
  · rintro ⟨xs,⟨_,h⟩,rfl⟩
    exact ⟨_,h,(Degree.root _ es).2.1.symm⟩
  · rintro ⟨f,h,rfl⟩
    obtain ⟨m,eq⟩ := cover f es
    have a := transfer (fun e he => (eq e he).symm) h
    exact ⟨_,⟨m,a.1⟩,(Degree.root _ es).2.1.trans a.2⟩

def solve (es : List (Row p w)) := (values es).max?

theorem infeasible (es : List (Row p w)) :
    solve es = none ↔ ¬ ∃ f, Restricted f es := by
  rw [solve,List.max?_eq_none_iff,List.eq_nil_iff_forall_not_mem]
  constructor
  · rintro absent ⟨f,h⟩
    exact absent _ ((member es _).mpr ⟨f,h,rfl⟩)
  · intro absent z hz
    obtain ⟨f,h,_⟩ := (member es z).mp hz
    exact absent ⟨_,h⟩

theorem optimum (es : List (Row p w)) (z : Int) :
    solve es = some z ↔
      (∃ f, Restricted f es ∧ score f es = z) ∧ ∀ g, Restricted g es → score g es ≤ z := by
  rw [solve,List.max?_eq_some_iff,member]
  apply and_congr_right
  intro _
  constructor
  · intro best g h
    exact best _ ((member es _).mpr ⟨g,h,rfl⟩)
  · intro best y hy
    obtain ⟨g,h,rfl⟩ := (member es y).mp hy
    exact best g h

end URMBitRun.Graph.Reference

#print axioms URMBitRun.Graph.Reference.size
#print axioms URMBitRun.Graph.Reference.cover
#print axioms URMBitRun.Graph.Reference.transfer
#print axioms URMBitRun.Graph.Reference.test
#print axioms URMBitRun.Graph.Reference.member
#print axioms URMBitRun.Graph.Reference.infeasible
#print axioms URMBitRun.Graph.Reference.optimum
