import MathProofs.DyadicRank.StoredBodyLoad
import MathProofs.DyadicRank.StoredDual
import MathProofs.DyadicRank.StoredPadHost

/-! Interpret the two coordinates of a loaded port in the ring of dual
numbers. Lift the retained host once. The contraction takes its values
and directions from the same doubled grid as the walk program. -/
noncomputable section
namespace DyadicRank.StoredRetained
open StoredBody StoredWalk
variable {n q : ℕ}

def dual (x : PairMod q) : DualNumber (ZMod q) := (x.1,x.2)

theorem dual_add (x y : PairMod q) :
    dual (combineJet false x y) = dual x + dual y := rfl

theorem dual_mul (x y : PairMod q) :
    dual (combineJet true x y) = dual x * dual y := by
  apply TrivSqZeroExt.ext
  · rfl
  · rw [DualNumber.snd_mul]
    change x.2*y.1 + y.2*x.1 = x.1*y.2 + x.2*y.1
    ac_rfl

variable (m : ℕ → PairMod q)

def readJet (e : Expr) := dual (eval combineJet m e)

theorem sum_chain {α : Type} (f : α → Expr) (e : Expr) (xs : List α) :
    readJet m (chain false f e xs) = (xs.map fun x => readJet m (f x)).sum + readJet m e := by
  induction xs with
  | nil => rw [chain,List.map_nil,List.sum_nil,zero_add]
  | cons x xs ih =>
    rw [chain,List.map_cons,List.sum_cons]
    unfold readJet at ih ⊢
    rw [eval,dual_add,ih,add_assoc]

theorem prod_chain {α : Type} (f : α → Expr) (e : Expr) (xs : List α) :
    readJet m (chain true f e xs) = (xs.map fun x => readJet m (f x)).prod * readJet m e := by
  induction xs with
  | nil => rw [chain,List.map_nil,List.prod_nil,one_mul]
  | cons x xs ih =>
    rw [chain,List.map_cons,List.prod_cons]
    unfold readJet at ih ⊢
    rw [eval,dual_mul,ih,mul_assoc]

def portRow (i : ℕ) (x : Fin (n+n)) := dual (m (loc n i x.val))

def middleRows (p n : ℕ) :=
  (List.finRange p).map fun i => portRow (n := n) m (i.val+2)

def pairValue (p : ℕ) (G : Graph (n+n)) (x y : Fin (n+n)) :=
  if x ≠ y then portRow m 0 x * portRow m 1 y *
    ((List.finRange p).map fun i =>
      Hier.kernel (Sparse.edge (DualNumber (ZMod q)) G) [portRow m (i.val+2)] x y).prod
  else 0

def contraction (p R : ℕ) (o : Order (Fin (n+n)))
    (a : Hier.Store (Fin (n+n)) (ZMod q) (depth o)) (v : ℕ → PairMod q) :=
  let h := Hier.mapStore (algebraMap (ZMod q) (DualNumber (ZMod q))) (depth o) a
  Hier.count R false ((middleRows v p n).map fun z => [z]) (portRow v 0) (portRow v 1)
    (depth o) o.vertices (Hier.stored o h)

theorem contraction_eq (p R : ℕ) {o : Order (Fin (n+n))} {G : Graph (n+n)}
    {a : Hier.Store (Fin (n+n)) (ZMod q) (depth o)}
    (ha : Hier.Holds (Sparse.edge (ZMod q) G) (depth o) o.vertices a) :
    contraction p R o a m = ∑ x, ∑ y, pairValue m p G x y := by
  have hh := Hier.map_holds (algebraMap (ZMod q) (DualNumber (ZMod q))) G _ _ _ ha
  unfold contraction
  dsimp only
  rw [Hier.count_eq _ _ _ _ _ (Hier.kernel (Sparse.edge (DualNumber (ZMod q)) G))
    _ _ _ o.nodup (fun _ => Hier.stored_kernel _ _ _ _ hh),o.covers]
  simp only [rect,Hier.summand,Bool.false_eq_true,false_or,pairValue,middleRows,
    List.map_map,Function.comp_def]

end DyadicRank.StoredRetained
