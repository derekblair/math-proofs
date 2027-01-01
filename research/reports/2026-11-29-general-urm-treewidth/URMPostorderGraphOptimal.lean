import URMPostorderGraphStrategy

/-!
A candidate displaced at a child still has a representative of at
least its value in the same key. At the empty root a single probe
suffices, including when two equal-load rivals have different edges.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Profiles
open Degree Typed Rival
open Script (Code)
variable {p w t : Nat} {es : List (Row p w)}

private theorem raiseScore {v z : Int} {k : Key t} {xs : Rows (Key t) Int}
    (le : v ≤ z) (m : (k,z) ∈ xs) :
    ∃ y, (k,y) ∈ collect (alg t) xs ∧ v ≤ y := by
  obtain ⟨y,hy,h⟩ := Winners.dominates (alg t) (fun _ _ => rfl) xs m
  exact ⟨y,hy,Int.le_trans le h⟩

theorem dominates (f : Choice p w) (d : Code p w t) (ok : Live f d) :
    ∃ z, (key f d,z) ∈ solve (alg t) d ∧ value f d ≤ z := by
  induction d with
  | leaf => exact ⟨0,List.mem_cons_self,Int.le_refl _⟩
  | add x i d ih =>
    obtain ⟨v,m,le⟩ := ih ok
    rw [solve]
    apply raiseScore le
    refine List.mem_flatMap.mpr ⟨_,m,?_⟩
    change (key f d,v) ∈ [(key f d,v+0)]
    rw [Int.add_zero]
    exact List.mem_cons_self
  | drop x i d ih =>
    obtain ⟨v,m,le⟩ := ih ok
    rw [solve]
    apply raiseScore le
    refine List.mem_flatMap.mpr ⟨_,m,?_⟩
    change (forgetKey i (key f d),v) ∈ [(forgetKey i (key f d),v+0)]
    rw [Int.add_zero]
    exact List.mem_cons_self
  | edge e i j d ih =>
    obtain ⟨yes,test⟩ := (live_edge ..).mp ok
    obtain ⟨v,m,le⟩ := ih yes
    rw [solve]
    apply raiseScore (Int.add_le_add le (Int.le_refl (weight (f e) e.2.2.2.toInt)))
    exact List.mem_flatMap.mpr ⟨_,m,(oneEdge ..).mpr ⟨f e,test,rfl⟩⟩
  | join l r il ir =>
    obtain ⟨a,b,test⟩ := (live_join ..).mp ok
    obtain ⟨v,m,le⟩ := il a
    obtain ⟨z,n,ge⟩ := ir b
    rw [solve]
    apply raiseScore (Int.add_le_add le ge)
    exact List.mem_flatMap.mpr ⟨_,m,List.mem_flatMap.mpr ⟨_,n,(both ..).mpr ⟨test,rfl⟩⟩⟩

theorem accepts (h : Simple.Promise es) (f : Choice p w) :
    Restricted f es ↔ Live f (tree es) ∧ key f (tree es) = initial (width es) := by
  have nd : Fresh (tree es) := (Simple.root h).2.2.2.1
  have empty (g : Choice p w) : (run g (tree es)).load = zero (width es) :=
    funext (Degree.root g es).2.2
  rw [certificate]
  apply and_congr_right
  intro ok
  constructor
  · intro unique
    rw [key,initial,empty]
    apply congrArg (Prod.mk _)
    apply List.filter_congr
    intro x _
    have eq : x ∈ raw f (tree es) ↔ x ∈ [(zero ((URMSeparator.Build.group names es).2.2.width names),true)] := by
      constructor
      · intro m
        obtain ⟨g,pass,rfl⟩ := sound f nd x m
        rw [List.mem_singleton,witness,empty,unique g pass]
        rfl
      · intro m
        have pass := (Rival.root f f es).1.mpr (fun _ => rfl)
        have yes := (Rival.root f f es).2.mpr (fun _ _ => rfl)
        have mem := complete f f ok pass (fun i => bit f ok i)
        rw [normal_iff,witness,empty,yes] at mem
        rw [List.mem_singleton] at m
        exact m.symm ▸ mem.2
    exact decide_eq_decide.mpr eq
  · intro eq g pass
    have le (i) : (run g (tree es)).load i ≤ 1 := by rw [empty]; exact Nat.zero_le _
    have mem : witness f g (tree es) ∈ (key f (tree es)).2 := complete f g ok pass le
    rw [eq] at mem
    have sameRow := List.mem_singleton.mp ((normal_iff _ _).mp mem).2
    exact congrArg Prod.snd sameRow

def optimum (es : List (Row p w)) : Option Int :=
  probe (initial (width es)) (solve (alg (width es)) (tree es))

theorem attained (h : Simple.Promise es) {z : Int} (eq : optimum es = some z) :
    ∃ f, Restricted f es ∧ score f es = z := by
  have m := (Winners.read _ (distinct (tree es)) _ z).mp eq
  obtain ⟨f,ok,hf⟩ := realized _ (Simple.root h).2.2.2.1 _ m
  exact ⟨f,(accepts h f).mpr ⟨ok,congrArg Prod.fst hf⟩,
    (Degree.root f es).2.1.symm.trans (congrArg Prod.snd hf)⟩

theorem upper (h : Simple.Promise es) (f : Choice p w) (hf : Restricted f es) :
    ∃ z, optimum es = some z ∧ score f es ≤ z := by
  obtain ⟨ok,eq⟩ := (accepts h f).mp hf
  obtain ⟨z,m,le⟩ := dominates f _ ok
  rw [eq] at m
  exact ⟨z,(Winners.read _ (distinct (tree es)) _ _).mpr m,by
    rw [← (Degree.root f es).2.1]; exact le⟩

theorem equivalent (h : Simple.Promise es) : optimum es = Reference.solve es := by
  cases e : optimum es with
  | none =>
    symm
    apply (Reference.infeasible es).mpr
    rintro ⟨f,hf⟩
    obtain ⟨_,eq,_⟩ := upper h f hf
    rw [e] at eq
    contradiction
  | some z =>
    symm
    refine (Reference.optimum es z).mpr ⟨attained h e,?_⟩
    intro f hf
    obtain ⟨v,eq,le⟩ := upper h f hf
    rw [e,Option.some.injEq] at eq
    exact eq.symm ▸ le

end URMBitRun.Graph.Profiles

#print axioms URMBitRun.Graph.Profiles.dominates
#print axioms URMBitRun.Graph.Profiles.accepts
#print axioms URMBitRun.Graph.Profiles.attained
#print axioms URMBitRun.Graph.Profiles.upper
#print axioms URMBitRun.Graph.Profiles.equivalent
