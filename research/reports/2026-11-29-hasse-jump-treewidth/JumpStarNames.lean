import JumpStarLists

/-! # The six families of item names in generation order -/

namespace JumpStar.Matrix
open HasseTreedepth Param HasseStarForest CliqueNetwork PartiteClique

variable (g : GraphCode) {k : ℕ} (hk : 2 ≤ k)

theorem edge_iff (a : Fin (net g hk).m) (xy : Fin g.m × Fin g.m) :
    xy ∈ (copies g k).edgeSet (leftC (net g hk).sh a) (rightC (net g hk).sh a) ↔
      g.graph.Adj xy.1 xy.2 := by
  have h := mem_edgeSet_iff g.graph k (i := leftC (net g hk).sh a)
    (j := rightC (net g hk).sh a) (u := xy.1) (v := xy.2)
  exact h.trans ⟨fun t => t.2,fun t => ⟨t.ne,t⟩⟩

abbrev Names := Fin 1 ⊕ (Fin (net g hk).m × Arc g) ⊕
  (Fin (net g hk).m × Fin ((net g hk).U + 1)) ⊕
  (Fin (net g hk).m × Fin g.m) ⊕ (Fin (net g hk).m × Fin g.m) ⊕ (Fin k × Fin g.m)

noncomputable def name : (net g hk).Item → Names g hk
  | .source => .inl 0
  | .edge a e => .inr (.inl (a,⟨e.val,(edge_iff g hk a e.val).mp e.property⟩))
  | .carry a q => .inr (.inr (.inl (a,q)))
  | .left a x => .inr (.inr (.inr (.inl (a,x))))
  | .right a y => .inr (.inr (.inr (.inr (.inl (a,y)))))
  | .sel i x => .inr (.inr (.inr (.inr (.inr (i,x)))))

noncomputable def item : Names g hk → (net g hk).Item
  | .inl _ => .source
  | .inr (.inl (a,e)) => .edge a ⟨e.val,(edge_iff g hk a e.val).mpr e.property⟩
  | .inr (.inr (.inl (a,q))) => .carry a q
  | .inr (.inr (.inr (.inl (a,x)))) => .left a x
  | .inr (.inr (.inr (.inr (.inl (a,y))))) => .right a y
  | .inr (.inr (.inr (.inr (.inr (i,x))))) => .sel i x

noncomputable def names : (net g hk).Item ≃ Names g hk where
  toFun := name g hk
  invFun := item g hk
  left_inv e := by cases e <;> rfl
  right_inv x := by
    rcases x with z | ⟨a,e⟩ | ⟨a,q⟩ | ⟨a,v⟩ | ⟨a,v⟩ | ⟨i,v⟩
    · exact congrArg Sum.inl (Subsingleton.elim (0 : Fin 1) z)
    all_goals rfl

noncomputable def numbering : (net g hk).Item ≃ Fin (FinEnum.card (Names g hk)) :=
  (names g hk).trans FinEnum.equiv

/-- A kind, an injector or colour, and up to two arguments. -/
abbrev Key := ℕ × ℕ × ℕ × ℕ

def key : Names g hk → Key
  | .inl _ => (0,0,0,0)
  | .inr (.inl (a,e)) => (1,a.val,e.val.1.val,e.val.2.val)
  | .inr (.inr (.inl (a,q))) => (2,a.val,q.val,0)
  | .inr (.inr (.inr (.inl (a,x)))) => (3,a.val,x.val,0)
  | .inr (.inr (.inr (.inr (.inl (a,y))))) => (4,a.val,y.val,0)
  | .inr (.inr (.inr (.inr (.inr (i,x))))) => (5,i.val,x.val,0)

def keys (k n m u : ℕ) (es : Pairs) : List Key :=
  (List.range 1).map (fun _ => (0,0,0,0)) ++
  ((((List.range m).product es).map fun x => (1,x.1,x.2.1,x.2.2)) ++
  ((((List.range m).product (List.range (u+1))).map fun x => (2,x.1,x.2,0)) ++
  ((((List.range m).product (List.range n)).map fun x => (3,x.1,x.2,0)) ++
  ((((List.range m).product (List.range n)).map fun x => (4,x.1,x.2,0)) ++
  (((List.range k).product (List.range n)).map fun x => (5,x.1,x.2,0))))))

theorem all_keys :
    (FinEnum.toList (Names g hk)).map (key g hk) =
      keys k g.m (net g hk).m (net g hk).U (arcs g.m (rowsOf g.adj)) := by
  rw [← arc_list]
  simp only [keys,FinEnum.toList_sum,FinEnum.toList_prod,FinEnum.toList_fin,List.map_append,
    List.map_map,← List.map_coe_finRange_eq_range,List.map_product]
  rfl

#print axioms edge_iff
#print axioms Names
#print axioms name
#print axioms item
#print axioms names
#print axioms numbering
#print axioms Key
#print axioms key
#print axioms keys
#print axioms all_keys
end JumpStar.Matrix
