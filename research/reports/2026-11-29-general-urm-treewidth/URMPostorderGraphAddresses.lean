import URMPostorderGraphPrune

/-!
The tree of addresses is itself the assignment for positional records.
Its leaves permute the whole index interval, even when the underlying
rows coincide. Dereferencing recovers every field of the list grouping.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Trim
open URMSeparator
open Claim (Pred)
variable {p w : Nat}

def row (es : List (Row p w)) (i : Nat) : Row p w := es[i]?.getD default

theorem index (es : List (Row p w)) : (List.range es.length).map (row es) = es := by
  apply List.ext_getElem
  · simp
  intro i _ h
  simp [row,h]

private theorem chosen (g : Nat → Bool) (i n : Nat) :
    hits i ((List.range' i n).map g) = (List.range' i n).filter g := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [List.range'_succ,List.map_cons,hits,ih,List.filter_cons]

theorem selected (es : List (Row p w)) (g : Pred p w) :
    hits 0 (es.map g) = (List.range es.length).filter (g ∘ row es) := by
  have a := chosen (g ∘ row es) 0 es.length
  rw [← List.range_eq_range',← List.map_map,index] at a
  exact a

private theorem covers (es : List (Row p w)) (d : Bags) (i : Nat) :
    Shape.covered (names ∘ row es) d i = Shape.covered names d (row es i) := by
  induction d with
  | empty => rfl
  | bag _ _ _ _ l r => rw [Shape.covered,Shape.covered,l,r]; rfl

def slice (es : List (Row p w)) (d : Bags) (f : Pred p w) :=
  (List.range es.length).filter (Claim.take f (Shape.covered names d) ∘ row es)

theorem identify (es : List (Row p w)) (d : Bags) (f : Pred p w) :
    shape es d f = Shape.assign (names ∘ row es) d (slice es d f) := by
  induction d generalizing f with
  | empty =>
    have nil : (List.range es.length).filter (fun _ => false) = [] := by
      generalize List.range es.length = xs
      induction xs <;> simp_all
    simp [shape,Shape.assign,slice,Claim.take,Shape.covered,Function.comp_def,nil,Shape.chain]
  | bag s j l r il ir =>
    rw [shape,il,ir,Shape.assign,chain,selected]
    simp only [slice,List.filter_filter]
    have join {a b x y : Shape Nat} (h : a = x) (k : b = y) :
        Shape.branch a b = Shape.branch x y := by rw [h,k]
    have same (v z : Nat → Bool) (eq : ∀ i, v i = z i) :
        (List.range es.length).filter v = (List.range es.length).filter z :=
      congrArg (fun h => (List.range es.length).filter h) (funext eq)
    refine join (congrArg Shape.chain (same _ _ ?_))
      (join (congrArg (Shape.assign _ l) (same _ _ ?_))
        (congrArg (Shape.assign _ r) (same _ _ ?_)))
    all_goals
      intro i
      simp only [Function.comp_apply,Claim.take,Claim.after,Claim.keep,covers,
        Shape.covered,Shape.here]
      cases f (row es i) <;> cases Shape.covered names l (row es i) <;>
        cases Shape.covered names r (row es i) <;>
        cases decide ((names (row es i)).1 ∈ s ∧ (names (row es i)).2 ∈ s) <;> rfl

theorem full (es : List (Row p w)) :
    ordered es = Shape.assign (names ∘ row es) (Owners.bags es) (List.range es.length) := by
  rw [ordered,identify,slice]
  apply congrArg
  apply List.filter_eq_self.mpr
  intro i hi
  have m : row es i ∈ (List.range es.length).map (row es) := List.mem_map.mpr ⟨i,hi,rfl⟩
  rw [index] at m
  exact Owners.covered es _ m

theorem addresses (es : List (Row p w)) :
    (ordered es).Trim ∧ (ordered es).rows.Perm (List.range es.length) := by
  rw [full]
  exact ⟨Shape.assign_trim _ _ _,Shape.assign_rows _ _ _⟩

def fetch (es : List (Row p w)) : Shape Nat → Shape (Row p w)
  | .nil => .nil
  | .edge i => .edge (row es i)
  | .fork x y => .fork (fetch es x) (fetch es y)

private theorem branch (es : List (Row p w)) (x y : Shape Nat) :
    fetch es (Shape.branch x y) = Shape.branch (fetch es x) (fetch es y) := by
  cases x <;> cases y <;> rfl

private theorem load (es : List (Row p w)) (xs : List Nat) :
    fetch es (Shape.chain xs) = Shape.chain (xs.map (row es)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [Shape.chain,branch,ih,List.map_cons,Shape.chain]; rfl

theorem restore (es : List (Row p w)) (d : Bags) (f : Pred p w) :
    fetch es (shape es d f) = Owners.result es d f := by
  induction d generalizing f with
  | empty => rfl
  | bag s j l r il ir =>
    rw [shape,branch,branch,il,ir,chain,load,selected,← List.filter_map,index,Owners.result]

theorem exactTree (es : List (Row p w)) :
    fetch es (ordered es) = (Build.group names es).2.2 := by
  have all : es.filter (Claim.take (fun _ => true) (Shape.covered names (Owners.bags es))) = es :=
    List.filter_eq_self.mpr (Owners.covered es)
  rw [ordered,restore,Owners.identify,all]
  rfl

end URMBitRun.Graph.Trim

#print axioms URMBitRun.Graph.Trim.index
#print axioms URMBitRun.Graph.Trim.selected
#print axioms URMBitRun.Graph.Trim.identify
#print axioms URMBitRun.Graph.Trim.full
#print axioms URMBitRun.Graph.Trim.addresses
#print axioms URMBitRun.Graph.Trim.restore
#print axioms URMBitRun.Graph.Trim.exactTree
