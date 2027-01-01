import URMPostorderGraphClaim
import URMPostorderGraphPlan

/-!
Interpret the physical ownership tape without evaluating any endpoint
test. An occurrence keeps its two flags, orientation and signed bits
by position in the restored columns. Empty groups are suppressed by
Shape.branch. Materializing a numbered tree is a separate task.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Owners
open URMSeparator
open Trial (Word)
open Mask (Tape Symbol)
open Claim (Pred)
variable {p w : Nat}

def pick : List (Row p w) → Word → List (Row p w)
  | e::es,x::xs => if x then e::pick es xs else pick es xs
  | _,_ => []

theorem picked (es : List (Row p w)) (f : Pred p w) :
    pick es (es.map f) = es.filter f := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [List.map_cons,pick,ih,List.filter_cons]

abbrev View (p w : Nat) := Word × List (Shape (Row p w))

def pull (es : List (Row p w)) : View p w → Symbol → View p w
  | (u,r),.row x => (x::u,r)
  | (u,r),.head false => ([],Shape.chain (pick es u)::r)
  | (u,l::v::r),.head true =>
    ([],Shape.branch (Shape.chain (pick es u)) (Shape.branch l v)::r)
  | _,_ => ([],[])

def read (es : List (Row p w)) (o : Tape) := o.foldl (pull es) ([],[])

private theorem bits (es xs : List (Row p w)) (f : Pred p w) (u : Word)
    (r : List (Shape (Row p w))) :
    (Claim.line xs f).reverse.foldl (pull es) (u,r) = (xs.map f++u,r) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rw [show Claim.line (e::xs) f = .row (f e)::Claim.line xs f from rfl,
      List.reverse_cons,List.foldl_append,ih]
    rfl

def result (es : List (Row p w)) : Bags → Pred p w → Shape (Row p w)
  | .empty,_ => .nil
  | .bag s _ l r,f =>
    let g : Pred p w := Shape.here names s
    let h := Claim.keep f g
    Shape.branch (Shape.chain (es.filter (Claim.take f g)))
      (Shape.branch (result es l h) (result es r (Claim.after h l)))

theorem decode (es : List (Row p w)) {d : Bags} {s t : Frame.Stack}
    (a : Traversal.Written p d s t) (f : Pred p w) (r : List (Shape (Row p w))) :
    (Claim.file es d f).reverse.foldl (pull es) ([],r) = ([],result es d f::r) := by
  induction a generalizing f r with
  | leaf u s =>
    simp only [Claim.file,Claim.block,List.append_nil,List.reverse_cons,List.foldl_append,
      bits,List.foldl_cons,List.foldl_nil,Coverage.fork,pull,picked,result]
    cases Shape.chain (es.filter (Claim.take f (Shape.here names (Reply.ids u)))) <;> rfl
  | fork u j a _ il ir =>
    simp only [Claim.file,Claim.block,List.reverse_append,List.reverse_cons,
      List.foldl_append,ir,il,bits,List.append_nil,List.foldl_cons,List.foldl_nil,
      (Coverage.nonempty a).1,pull,picked,result]

/-- At entry, f names the still unused occurrences. Each subtree
gets precisely its covered portion, except for earlier claims. -/
theorem identify (es : List (Row p w)) (d : Bags) (f : Pred p w) :
    result es d f = Shape.assign names d (es.filter (Claim.take f (Shape.covered names d))) := by
  induction d generalizing f with
  | empty =>
    rw [result,Shape.assign]
    unfold Claim.take
    have nil : es.filter (fun _ => false) = [] := by
      induction es <;> simp_all
    simp [Shape.covered,nil,Shape.chain]
  | bag s j l r il ir =>
    rw [result,il,ir,Shape.assign]
    simp only [List.filter_filter,Shape.covered]
    have join {a b x y : Shape (Row p w)} (h : a = x) (k : b = y) :
        Shape.branch a b = Shape.branch x y := by rw [h,k]
    have same (v z : Pred p w) (eq : ∀ e, v e = z e) : es.filter v = es.filter z :=
      congrArg (fun h => es.filter h) (funext eq)
    refine join (congrArg Shape.chain (same _ _ ?_))
      (join (congrArg (Shape.assign names l) (same _ _ ?_))
        (congrArg (Shape.assign names r) (same _ _ ?_)))
    all_goals
      intro e
      simp only [Claim.take,Claim.after,Claim.keep]
      cases f e <;> cases Shape.here names s e <;> cases Shape.covered names l e <;>
        cases Shape.covered names r e <;> rfl

def bags (es : List (Row p w)) :=
  (Build.search (Build.graph names es) (Build.labels names es)).2.2

theorem covered (es : List (Row p w)) (e : Row p w) (m : e ∈ es) :
    Shape.covered names (bags es) e = true := by
  obtain ⟨_,w⟩ := (Build.treewidth_spec names es).1
  obtain ⟨_,_,_,h⟩ := Build.bound (Shape.distinct_nodup _) w.binary
  exact (Shape.covered_iff _ _ _).mpr (h.tree.edges _
    (Shape.distinct_mem.mpr (List.mem_flatMap.mpr ⟨e,m,by simp⟩)) _
    (Shape.distinct_mem.mpr (List.mem_flatMap.mpr ⟨e,m,by simp⟩))
    (List.any_eq_true.mpr ⟨e,m,by simp⟩))

def output (es : List (Row p w)) := (Claim.file es (bags es) (fun _ => true)).reverse

theorem agree (es : List (Row p w)) {o : Frame.Stack} (h : Traversal.Written p (bags es) [] o) :
    read es (output es) = ([],[(Build.group names es).2.2]) := by
  have all : es.filter (Claim.take (fun _ => true) (Shape.covered names (bags es))) = es := by
    apply List.filter_eq_self.mpr
    exact covered es
  rw [read,output,decode es h,identify,all]
  rfl

def planOf (r : Release.State) (o : Tape) : Option Plan :=
  let es := rows r.p r.w r.m r.data
  match read es o with
  | ([],[q]) => some ⟨r.input,r.p,r.w,q.width names,Slots.number names q⟩
  | _ => none

theorem numbered (es : List (Row p w)) (tail : Word) {o : Frame.Stack}
    (h : Traversal.Written p (bags es) [] o) :
    planOf (Release.start es tail) (output es) = plan (packet es++tail) := by
  simp only [planOf,Release.start,recover,agree es h,plan,grouped,Option.map_some]

end URMBitRun.Graph.Owners

#print axioms URMBitRun.Graph.Owners.picked
#print axioms URMBitRun.Graph.Owners.decode
#print axioms URMBitRun.Graph.Owners.identify
#print axioms URMBitRun.Graph.Owners.covered
#print axioms URMBitRun.Graph.Owners.agree
#print axioms URMBitRun.Graph.Owners.numbered
