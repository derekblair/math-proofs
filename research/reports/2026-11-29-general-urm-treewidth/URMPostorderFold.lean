import URMPostorderBest

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold

variable {α β : Type} {p : ℕ}

/-- Insert the new element at every position except the last.
Each insertion is passed straight to the consumer. -/
def insertions (x : α) : List α → (β → List α → β) → β → β
  | [],_,z => z
  | y :: ys,f,z =>
    insertions x ys (fun b us => f b (y::us)) (f z (x::y::ys))

theorem insertions_eq (x : α) (ys : List α) (f : β → List α → β) (z : β) :
    insertions x ys f z = (List.permutationsAux2 x [] [] ys id).2.foldl f z := by
  induction ys generalizing f z with
  | nil => rfl
  | cons y ys ih =>
    rw [insertions,ih,List.permutationsAux2_snd_cons,List.foldl_cons]
    simp only [List.append_nil,id_eq]
    rw [← List.map_permutationsAux2 x [] ys (fun us => y :: us),List.foldl_map]

/-- At a last element x, first fold the permutations ending in x.
The other permutations use nonterminal insertions of x into orders
of the reversed prefix. This preserves the original tie order. -/
def orders : ℕ → List α → (β → List α → β) → β → β
  | 0,xs,f,z => f z xs
  | n+1,xs,f,z =>
    match xs.reverse with
    | [] => f z []
    | x :: rev =>
      let a := orders n rev.reverse (fun b ys => f b (ys ++ [x])) z
      orders n rev (fun b ys => insertions x ys f b) a

theorem orders_eq (n : ℕ) (xs : List α) (f : β → List α → β) (z : β)
    (fuel : xs.length ≤ n) : orders n xs f z = xs.permutations.foldl f z := by
  induction n generalizing xs f z with
  | zero =>
    have eq := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fuel)
    simp [eq,orders]
  | succ n ih =>
    induction xs using List.reverseRecOn with
    | nil => simp [orders]
    | append_singleton xs x _ =>
      have len : xs.length ≤ n := by simpa using fuel
      have rev : xs.reverse.length ≤ n := by simpa using len
      have left := fun g b => ih xs g b len
      have right := fun g b => ih xs.reverse g b rev
      rw [orders,List.reverse_append,List.reverse_singleton,List.singleton_append]
      simp only [List.reverse_reverse,List.permutations_append,List.permutationsAux_cons,
        List.permutationsAux_nil,List.foldr_permutationsAux2,List.append_nil,List.foldl_append,
        List.foldl_map,List.foldl_flatMap,left,right,insertions_eq]

/-- A split holds the current left tree while folding the right
choices. The consumers, including the outer accumulator, are passed
through both recursions. No list of products is built. -/
def trees : ℕ → List (Sym2 (BitVec p)) → (β → Shape (BitVec p) → β) → β → β
  | 0,_,_,z => z
  | n+1,es,f,z =>
    (List.range (es.length-1)).foldl (fun a i =>
      trees n (es.take (i+1)) (fun b l =>
        trees n (es.drop (i+1)) (fun c r => f c (fork l r)) b) a)
      ((atoms es).foldl f z)

theorem trees_eq (n : ℕ) (es : List (Sym2 (BitVec p))) (f : β → Shape (BitVec p) → β)
    (z : β) : trees n es f z = (brackets n es).foldl f z := by
  induction n generalizing es f z with
  | zero => rfl
  | succ n ih =>
    simp only [trees,brackets,ih,List.foldl_append,List.foldl_flatMap,List.foldl_map]

def scan (es : List (Sym2 (BitVec p))) (f : β → Shape (BitVec p) → β) (z : β) :=
  orders es.length es (fun b xs => trees (es.length+1) xs f b) z

theorem scan_eq (es : List (Sym2 (BitVec p))) (f : β → Shape (BitVec p) → β) (z : β) :
    scan es f z = (candidates es).foldl f z := by
  rw [scan,orders_eq _ _ _ _ le_rfl,candidates,List.foldl_flatMap]
  simp only [trees_eq]

theorem visits (es : List (Sym2 (BitVec p))) :
    scan es (fun a _ => a+1) (0 : ℕ) =
      Nat.factorial es.length * (2^es.length * catalan (es.length-1)) := by
  have count (xs : List (Shape (BitVec p))) (n : ℕ) :
      xs.foldl (fun a _ => a+1) n = n + xs.length := by
    induction xs generalizing n with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,ih,List.length_cons]; omega
  rw [scan_eq,count,zero_add,candidates_length]

def improve : Option (Shape (BitVec p)) → Shape (BitVec p) → Option (Shape (BitVec p)) :=
  List.argAux (fun a b => a.width < b.width)

def winner (es : List (Sym2 (BitVec p))) := (scan es improve none).getD nil

/-- The entire selected tree is unchanged, even in ties. -/
theorem winner_eq (es : List (Sym2 (BitVec p))) : winner es = best es := by
  rw [winner,scan_eq]
  rfl

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.insertions_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.orders_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.trees_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.scan_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.visits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.winner_eq
