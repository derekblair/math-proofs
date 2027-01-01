import URMCanonGather

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
open URMChoice
variable {R : Type} [CommRing R] {b : ℕ}

/-- Take the row of a successful compression before calling key. -/
def rawFinish (delta : ℤ) (factor : R) (e : URMForestLift.Reduction.Output.Entry b) :
    State b × Value R :=
  (⟨e.1,e.2.1,e.2.2.1⟩,delta,(e.2.2.2 : R)*factor)

def rawIntro (x : Fin b) (u : State b) : Rows (State b) R :=
  let s := u.2.2
  if s.1 x then [] else
    (u,0,1) :: (insertCodes s).map fun c => (⟨u.1,u.2.1,Introduce.activate s x c⟩,0,1)

def rawForget (x : Fin b) (u : State b) : Rows (State b) R :=
  (Forget.branch u.2.2 x).toList.map (rawFinish 0 1)

def rawEdge (X : R) (x y : Fin b) (req allow : Bool) (w : ℤ) (u : State b) :
    Rows (State b) R :=
  (if req then [] else (Edge.branch u.2.2 x y false).toList.map (rawFinish 0 1)) ++
  (if allow then (Edge.branch u.2.2 x y true).toList.map (rawFinish w (-X)) else [])

def rawJoin (u v : State b) : Rows (State b) R :=
  ((joinCodes u.2.2 v.2.2).filterMap (RowJoin.combine u.2.2 v.2.2)).map (rawFinish 0 1)

/-- As in incoming, use the already completed child tables. Neither
the emission order nor the multiplicity of any row is changed. -/
def rawRows (X : R) : Tree b → Rows (State b) R
  | .empty => [(⟨0,0,initial b⟩,0,1)]
  | .add x t => bindRows (table (compile X t)) (rawIntro x)
  | .drop x t => bindRows (table (compile X t)) (rawForget x)
  | .edge x y req allow w t => bindRows (table (compile X t)) (rawEdge X x y req allow w)
  | .join l r =>
    bindRows (table (compile X l)) fun u => bindRows (table (compile X r)) (rawJoin u)

theorem label_good {u : State b} (h : Good u) : labelOf u = u := by
  obtain ⟨n,m,x⟩ := u
  have eq : canonical x = x := h.2.2.2
  simp only [labelOf,key,eq]

theorem intro_labels (x : Fin b) (u : State b) (h : Good u) :
    mapKeys labelOf (rawIntro (R := R) x u) = introduce x u := by
  by_cases a : u.2.2.1 x = true
  · simp [rawIntro,introduce,a,mapKeys]
  · simp only [rawIntro,introduce,if_neg a,mapKeys,List.map_cons,label_good h,List.map_map,
      Function.comp_def] <;> rfl

theorem forget_labels (x : Fin b) (u : State b) :
    mapKeys labelOf (rawForget (R := R) x u) = forget x u := by
  simp only [rawForget,forget,mapKeys,List.map_map,Function.comp_def,rawFinish,finish,labelOf] <;> rfl

theorem edge_labels (X : R) (x y : Fin b) (req allow : Bool) (w : ℤ) (u : State b) :
    mapKeys labelOf (rawEdge X x y req allow w u) = edge X x y req allow w u := by
  cases req <;> cases allow <;>
    simp [rawEdge,edge,mapKeys,Function.comp_def,rawFinish,finish,labelOf] <;> rfl

theorem join_labels (u v : State b) :
    mapKeys labelOf (rawJoin (R := R) u v) = Program.join u v := by
  simp only [rawJoin,Program.join,mapKeys,List.map_map,Function.comp_def,rawFinish,finish,labelOf] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.label_good
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.intro_labels
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.forget_labels
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.edge_labels
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.join_labels
