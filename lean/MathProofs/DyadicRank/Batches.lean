import MathProofs.DyadicRank.Readers
import MathProofs.DyadicRank.WordRoute

/-! Bottom-up selection driven by the actual integer answers of the
array queries. An intersection is computed once per ordered pair in
a batch and its value supplied to the modular trials. The read total
and the elimination charge follow the same selected row identifiers. -/
noncomputable section
namespace DyadicRank.Arena
open Route Sparse Bits Finset
variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J] [Fintype J]

structure Run (I : Type) where
  ids : Finset I
  reads : ℕ
  adder : ℕ
  algebra : ℕ

def box (a : I → I → Sum) (f : Sum → ℕ) (s t : Finset I) :=
  ∑ i ∈ s, ∑ j ∈ t, f (a i j)

def batch (W : ℕ) (a : I → I → Sum) (s : Finset I) : Run I :=
  let cells := fun i j => a i j
  let u := wordMerge W (fun i j => (cells i j).value) s
  ⟨u.1,box cells Sum.reads s s,box cells Sum.columns s s,u.2⟩

def execute (W : ℕ) (a : I → I → Sum) : ℕ → List I → Run I
  | 0, vs => batch W a vs.toFinset
  | d+1, vs =>
    let l := execute W a d (left vs)
    let r := execute W a d (right vs)
    let t := batch W a (l.ids ∪ r.ids)
    ⟨t.ids,t.reads+(l.reads+r.reads),t.adder+(l.adder+r.adder),
      t.algebra+(l.algebra+r.algebra)⟩

omit [Fintype I] [DecidableEq I] in
theorem box_le (a : I → I → Sum) (ha : ∀ i j, (a i j).columns ≤ (a i j).reads)
    (s t : Finset I) : box a Sum.columns s t ≤ box a Sum.reads s t :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => ha _ _

theorem adder_le (W : ℕ) (a : I → I → Sum) (ha : ∀ i j, (a i j).columns ≤ (a i j).reads)
    (d : ℕ) (vs : List I) : (execute W a d vs).adder ≤ (execute W a d vs).reads := by
  induction d generalizing vs with
  | zero => exact box_le a ha vs.toFinset vs.toFinset
  | succ d ih =>
    let t := (execute W a d (left vs)).ids ∪ (execute W a d (right vs)).ids
    exact Nat.add_le_add (box_le a ha t t) (Nat.add_le_add (ih (left vs)) (ih (right vs)))

theorem execute_word (W : ℕ) (a : I → I → Sum) (d : ℕ) (vs : List I) :
    ((execute W a d vs).ids,(execute W a d vs).algebra) =
      wordTree W (fun i j => (a i j).value) d vs := by
  induction d generalizing vs with
  | zero => rfl
  | succ d ih =>
    rw [execute,wordTree,← ih,← ih]
    rfl

theorem execute_reads (a : I → I → Sum) (R : I → Finset J)
    (ha : ∀ i j, ((a i j).value : ℤ) = overlap R i j) (d : ℕ) (vs : List I) :
    (execute (limit J) a d vs).reads =
      ((tree R d vs).batches.map (fun s => box a Sum.reads s s)).sum := by
  have hi (d vs) : (execute (limit J) a d vs).ids = (tree R d vs).ids := by
    have e := execute_word (limit J) a d vs
    rw [show (fun i j => ((a i j).value : ℤ)) = overlap R from funext fun i => funext (ha i)] at e
    exact (congrArg Prod.fst e).trans (tree_price R d vs).1
  induction d generalizing vs with
  | zero => simp [execute,batch,tree]
  | succ d ih =>
    simp only [execute,batch,hi,ih,tree,List.map_cons,List.map_append,List.sum_cons,List.sum_append]

variable {n : ℕ}

def field (h : Heap n) (p : ℕ) (xs : List (Fin n)) :=
  fun i j : xs.toFinset => query h p i.val j.val

def directed (h : Heap n) (p : ℕ) (xs : List (Fin n)) : Run xs.toFinset :=
  let o := listing xs.toFinset
  let a := field h p xs
  let t := execute (limit (Fin n)) a (depth o) o.vertices
  ⟨t.ids,t.reads+box a Sum.reads univ t.ids,t.adder+box a Sum.columns univ t.ids,t.algebra⟩

variable {N : Input n} {xs ys : List (Fin n)} {p : ℕ} {h : Heap n}

theorem directed_spec (t : Index h p (panel N xs ys).1) :
    let r := directed h p xs
    let b := (panel N xs ys).1
    r.ids = (selectPanel xs b).1 ∧ r.algebra = (selectPanel xs b).2 ∧
      r.reads = queries N xs ys b ∧ r.adder ≤ r.reads := by
  let b := (panel N xs ys).1
  let a := field h p xs
  let R := support N xs.toFinset ys.toFinset
  let o := listing xs.toFinset
  let z := execute (limit (Fin n)) a (depth o) o.vertices
  have hg (i : xs.toFinset) := (panel_spec N xs ys i.val (List.mem_toFinset.mp i.property)).1
  have he (i j : xs.toFinset) := Arena.query_eq t _ _ (hg i) (hg j)
  have hv : (fun i j => ((a i j).value : ℤ)) =
      (fun i j : xs.toFinset => (dot b i.val j.val).1) :=
    funext fun i => funext fun j => (he i j).1
  have hu : (z.ids,z.algebra) = selectPanel xs b := by
    rw [show (z.ids,z.algebra) = _ from execute_word (limit (Fin n)) a (depth o) o.vertices,hv]
    rfl
  have hi : z.ids = (plan R o).ids :=
    (congrArg Prod.fst hu).trans (selectPanel_spec N xs ys).1
  have ha (i j) : ((a i j).value : ℤ) = overlap R i j :=
    (he i j).1.trans (dot_spec N xs ys i j).1
  have hh (i j) : (a i j).columns ≤ (a i j).reads := (he i j).2.2
  refine ⟨congrArg Prod.fst hu,congrArg Prod.snd hu,?_,
    Nat.add_le_add (adder_le _ _ hh _ _) (box_le _ hh _ _)⟩
  have hb : box a Sum.reads = queryCost xs b := by
    funext s u
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => (he i j).2.1
  change z.reads + box a Sum.reads univ z.ids = _
  rw [hi,show z.reads = _ from execute_reads a R ha (depth o) o.vertices,hb]
  rfl

end DyadicRank.Arena
