import Std

namespace SliceSummary

inductive Tag (α : Type) where
  | empty
  | one (x : α)
  | many (x y : α)

def exact {α : Type} (a : α → Prop) : Tag α → Prop
  | .empty => ∀ x, ¬ a x
  | .one x => ∀ y, a y ↔ y=x
  | .many x y => a x ∧ a y ∧ x ≠ y

def sum {α : Type} (op : α → α → α) (a b : α → Prop) : α → Prop :=
  fun c => ∃ x y, a x ∧ b y ∧ op x y=c

def union {α : Type} (a b : α → Prop) : α → Prop := fun x => a x ∨ b x

def sumTag {α : Type} (op : α → α → α) : Tag α → Tag α → Tag α
  | .empty, _ => .empty
  | _, .empty => .empty
  | .one x, .one y => .one (op x y)
  | .one x, .many y z => .many (op x y) (op x z)
  | .many x y, .one z => .many (op x z) (op y z)
  | .many x y, .many z _w => .many (op x z) (op y z)

theorem sum_exact {α : Type} {op : α → α → α} {a b : α → Prop}
    (injL : ∀ (x y z : α), op x y = op x z → y=z)
    (injR : ∀ (x y z : α), op x z = op y z → x=y)
    (ta tb : Tag α) (ha : exact a ta) (hb : exact b tb) :
    exact (sum op a b) (sumTag op ta tb) := by
  cases ta with
  | empty =>
    intro x ⟨y,z,hy,_,_⟩
    exact ha y hy
  | one x =>
    cases tb with
    | empty =>
      intro x ⟨y,z,_,hz,_⟩
      exact hb z hz
    | one y =>
      intro z
      constructor
      · rintro ⟨u,v,hu,hv,w⟩
        rw [(ha u).mp hu,(hb v).mp hv] at w
        exact w.symm
      · intro hz
        exact ⟨x,y,(ha x).mpr rfl,(hb y).mpr rfl,hz.symm⟩
    | many y z =>
      exact ⟨⟨x,y,(ha x).mpr rfl,hb.1,rfl⟩,
        ⟨x,z,(ha x).mpr rfl,hb.2.1,rfl⟩,fun eq => hb.2.2 (injL x y z eq)⟩
  | many x y =>
    cases tb with
    | empty =>
      intro x ⟨y,z,_,hz,_⟩
      exact hb z hz
    | one z =>
      exact ⟨⟨x,z,ha.1,(hb z).mpr rfl,rfl⟩,
        ⟨y,z,ha.2.1,(hb z).mpr rfl,rfl⟩,fun eq => ha.2.2 (injR x y z eq)⟩
    | many z w =>
      exact ⟨⟨x,z,ha.1,hb.1,rfl⟩,
        ⟨y,z,ha.2.1,hb.1,rfl⟩,fun eq => ha.2.2 (injR x y z eq)⟩

def unionTag {α : Type} [DecidableEq α] : Tag α → Tag α → Tag α
  | .empty, b => b
  | a, .empty => a
  | .many a b, _ => .many a b
  | _, .many a b => .many a b
  | .one a, .one b => if a=b then .one a else .many a b

theorem union_exact {α : Type} [DecidableEq α] {a b : α → Prop}
    (ta tb : Tag α) (ha : exact a ta) (hb : exact b tb) :
    exact (union a b) (unionTag ta tb) := by
  cases ta with
  | empty =>
    have eq : union a b = b := funext fun x => propext ⟨fun h =>
      h.elim (fun q => (ha x q).elim) id,Or.inr⟩
    simpa [unionTag,eq] using hb
  | one x =>
    cases tb with
    | empty =>
      have eq : union a b = a := funext fun x => propext ⟨fun h =>
        h.elim id (fun q => (hb x q).elim),Or.inl⟩
      simpa [unionTag,eq] using ha
    | many y z =>
      exact ⟨Or.inr hb.1,Or.inr hb.2.1,hb.2.2⟩
    | one y =>
      by_cases he : x=y
      · subst y
        simp only [unionTag,exact,union]
        intro q
        rw [ha q,hb q,or_self]
      · simp only [unionTag,if_neg he]
        exact ⟨Or.inl ((ha x).mpr rfl),Or.inr ((hb y).mpr rfl),he⟩
  | many x y =>
    cases tb <;> exact ⟨Or.inl ha.1,Or.inl ha.2.1,ha.2.2⟩

def vec {k : Nat} (a b : Fin k → Bool) : Fin k → Bool := fun i => Bool.xor (a i) (b i)

theorem vleft {k : Nat} (x y z : Fin k → Bool) (h : vec x y = vec x z) : y=z := by
  funext i
  have q := congrFun h i
  simp only [vec] at q
  cases hxi : x i <;> cases hyi : y i <;> cases hzi : z i <;> simp_all

theorem vright {k : Nat} (x y z : Fin k → Bool) (h : vec x z = vec y z) : x=y := by
  funext i
  have q := congrFun h i
  simp only [vec] at q
  cases hxi : x i <;> cases hyi : y i <;> cases hzi : z i <;> simp_all

end SliceSummary

#print axioms SliceSummary.sum_exact
#print axioms SliceSummary.union_exact
#print axioms SliceSummary.vleft
#print axioms SliceSummary.vright
