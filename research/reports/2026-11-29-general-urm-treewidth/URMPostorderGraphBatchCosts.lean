import URMPostorderGraphBatchFlags
import URMPostorderGraphCompactBounds

/-!
Batch normalization for the compact code, including a postorder list
of actual raw directories before collection. At an add, rerun the
identity normalization on the carried list. The sum covers every
offer, even one which loses. Constructing the two input tapes and
assembling the rest of a proposal are separate operations.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.BatchProbe
open Profiles
open Script (Code Unary)
variable {t p w : Nat}

def tests (t : Nat) := (loads t).map (·,false)

theorem compact (xs : List (Entry t)) :
    Span (step false) cells (space (2^(t+1)) xs.length (t+3))
      (start (dictionary (tests t)) (dictionary xs))
      (time (2^(t+1)) xs.length (t+3))
      (.done (Dict.idle (dictionary xs)) (Compact.flags (normal xs))) := by
  have a := pass false (dictionary (tests t)) (dictionary xs)
  have eq : answers false (dictionary (tests t)) (dictionary xs) =
      Compact.flags (normal xs) := by
    simp only [answers,dictionary,tests,List.map_map,Compact.flags]
    apply List.map_congr_left
    intro x m
    have h := (loads_iff x).mp m
    have k : (x,false) ∈ catalog t := (catalog_iff _).mpr h
    change decide (rival (x,false) ∈ xs.map rival) = decide ((x,false) ∈ normal xs)
    apply decide_eq_decide.mpr
    rw [List.mem_map,normal_iff,and_iff_right h]
    exact ⟨fun ⟨y,hy,e⟩ => (matchRival k y).mp e ▸ hy,fun hy => ⟨_,hy,rfl⟩⟩
  rw [eq,show (dictionary (tests t)).length = 2^(t+1) by
      rw [dictionary,tests,List.length_map,List.length_map,(sizes t).1],
    show (dictionary xs).length = xs.length from List.length_map _] at a
  exact a

abbrev RowOf (t : Nat) := Key t × Int
abbrev Jobs (t : Nat) := List (List (Entry t))

def limit (t : Nat) := Compact.limit t * Compact.limit t

def Aligned (xs : Jobs t) (ys : List (RowOf t)) :=
  xs.map normal = ys.map (fun y => y.1.2) ∧ ∀ x ∈ xs, x.length ≤ limit t

private theorem Aligned.append {xs us : Jobs t} {ys vs : List (RowOf t)}
    (l : Aligned xs ys) (r : Aligned us vs) : Aligned (xs++us) (ys++vs) := by
  refine ⟨by rw [List.map_append,List.map_append,l.1,r.1],?_⟩
  intro x m
  exact (List.mem_append.mp m).elim (l.2 x) (r.2 x)

private theorem flat {α : Type} (as : List α) (f : α → Jobs t) (g : α → List (RowOf t))
    (h : ∀ a ∈ as, Aligned (f a) (g a)) : Aligned (as.flatMap f) (as.flatMap g) := by
  induction as with
  | nil => exact ⟨rfl,by simp⟩
  | cons a as ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (h a List.mem_cons_self).append (ih (fun b m => h b (List.mem_cons_of_mem _ m)))

def single : Unary t → RowOf t → Jobs t
  | .add _,x => [x.1.2]
  | .drop i,x => [trim i x.1.1 x.1.2]
  | .edge i j req allow _,x =>
    ([false,true].filter fun b => takeOk i j req allow b x.1).map
      fun b => alternatives i j b x.1.2

def pair (x y : RowOf t) : Jobs t :=
  if Degree.bounded (plusLoad x.1.1 y.1.1) then [product x.1.2 y.1.2] else []

private theorem le (t : Nat) : 2*Compact.limit t ≤ limit t := by
  have h : 1 ≤ 2^(t+1) := Nat.pow_pos (by decide)
  exact Nat.mul_le_mul_right _ (show 2 ≤ Compact.limit t by unfold Compact.limit; omega)

private theorem one (u : Unary t) (x : RowOf t) (ok : Compact.Valid x.1) :
    Aligned (single u x) (Typed.single (alg t) u x) := by
  have h := le t
  cases u with
  | add i =>
    refine ⟨?_,?_⟩
    · change [normal x.1.2] = [x.1.2]
      rw [ok.2.1]
    · intro a m
      obtain rfl := List.mem_singleton.mp m
      have := Compact.directory ok
      omega
  | drop i =>
    refine ⟨rfl,?_⟩
    intro a m
    obtain rfl := List.mem_singleton.mp m
    have := (Compact.localSizes ok ok i i false).1
    omega
  | edge i j req allow z =>
    refine ⟨?_,?_⟩
    · simp only [single,Typed.single,Typed.scale,alg,unary,List.map_map,
        Function.comp_def,introduce]
    · intro a m
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
      exact Nat.le_trans (Compact.localSizes ok ok i j b).2.1 h

private theorem both (x y : RowOf t) (hx : Compact.Valid x.1) (hy : Compact.Valid y.1) :
    Aligned (pair x y) (Typed.pair (alg t) x y) := by
  simp only [pair,Typed.pair,Typed.scale,alg,join]
  split
  · refine ⟨rfl,?_⟩
    intro a m
    obtain rfl := List.mem_singleton.mp m
    exact (Compact.localSizes hx hy 0 0 false).2.2
  · exact ⟨rfl,by simp⟩

def rows (d : Code p w t) := (Work.run (alg t) d).rows

private theorem validRows (d : Code p w t) (h : Fresh d) (a : RowOf t) (m : a ∈ rows d) :
    Compact.Valid a.1 := by
  rw [rows,Work.correct] at m
  obtain ⟨f,ok,rfl⟩ := realized d h a m
  exact Compact.keyValid f d ok

def batches : Code p w t → Jobs t
  | .leaf => [[(zero t,true)]]
  | .add _ i d => batches d ++ (rows d).flatMap (single (.add i))
  | .drop _ i d => batches d ++ (rows d).flatMap (single (.drop i))
  | .edge e i j d =>
    batches d ++ (rows d).flatMap (single (.edge i j e.2.1 e.2.2.1 e.2.2.2.toInt))
  | .join l r => batches l ++ batches r ++
    (rows l).flatMap fun x => (rows r).flatMap (pair x)

def offers : Code p w t → List (RowOf t)
  | .leaf => (alg t).start
  | .add _ i d => offers d ++ (rows d).flatMap (Typed.single (alg t) (.add i))
  | .drop _ i d => offers d ++ (rows d).flatMap (Typed.single (alg t) (.drop i))
  | .edge e i j d =>
    offers d ++ (rows d).flatMap (Typed.single (alg t) (.edge i j e.2.1 e.2.2.1 e.2.2.2.toInt))
  | .join l r => offers l ++ offers r ++
    (rows l).flatMap fun x => (rows r).flatMap (Typed.pair (alg t) x)

theorem count (d : Code p w t) : (offers d).length = (Work.run (alg t) d).cost.offers := by
  induction d <;> simp only [offers,List.length_append,rows,Work.run,Work.one,Work.both,
    Work.finish,Work.add,Work.zero,Nat.zero_add, *]

theorem aligned (d : Code p w t) (nd : Fresh d) : Aligned (batches d) (offers d) := by
  have unaryStep (u : Unary t) (a : Code p w t) (ok : Fresh a) :
      Aligned ((rows a).flatMap (single u)) ((rows a).flatMap (Typed.single (alg t) u)) :=
    flat _ _ _ (fun x m => one _ _ (validRows _ ok x m))
  induction d with
  | leaf =>
    refine ⟨rfl,?_⟩
    intro a m
    obtain rfl := List.mem_singleton.mp m
    have h := le t
    unfold Compact.limit at h
    rw [List.length_singleton]
    omega
  | add _ i d ih => exact (ih nd).append (unaryStep (.add i) d nd)
  | drop _ i d ih => exact (ih nd).append (unaryStep (.drop i) d nd)
  | edge e i j d ih =>
    rw [Fresh,Simple.records,List.map_append,List.nodup_append] at nd
    exact (ih nd.1).append (unaryStep (.edge i j e.2.1 e.2.2.1 e.2.2.2.toInt) d nd.1)
  | join l r il ir =>
    rw [Fresh,Simple.records,List.map_append,List.nodup_append] at nd
    refine ((il nd.1).append (ir nd.2.1)).append ?_
    apply flat
    intro x hx
    apply flat
    intro y hy
    exact both x y (validRows _ nd.1 _ hx) (validRows _ nd.2.1 _ hy)

def fee (xs : List (Entry t)) := time (2^(t+1)) xs.length (t+3)
def per (t : Nat) := time (2^(t+1)) (limit t) (t+3)
def peak (t : Nat) := space (2^(t+1)) (limit t) (t+3)

private theorem price (xs : List (Entry t)) (h : xs.length ≤ limit t) :
    fee xs ≤ per t ∧ space (2^(t+1)) xs.length (t+3) ≤ peak t := by
  constructor
  · have a := Nat.mul_le_mul_right (3*(t+3)+4) h
    unfold fee per time Probe.time
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
  · have a := Nat.mul_le_mul_right (t+3) h
    unfold peak space
    omega

theorem scheduled (d : Code p w t) (nd : Fresh d) :
    (batches d).length = (Work.run (alg t) d).cost.offers ∧
    ((batches d).map fee).sum ≤ (Work.run (alg t) d).cost.offers * per t ∧
    ∀ xs ∈ batches d, Span (step false) cells (peak t)
      (start (dictionary (tests t)) (dictionary xs)) (fee xs)
      (.done (Dict.idle (dictionary xs)) (Compact.flags (normal xs))) := by
  obtain ⟨eq,small⟩ := aligned d nd
  have len := congrArg List.length eq
  rw [List.length_map,List.length_map,count] at len
  refine ⟨len,?_,?_⟩
  · rw [← len]
    have sum (xs : Jobs t) (ok : ∀ x ∈ xs, x.length ≤ limit t) :
        (xs.map fee).sum ≤ xs.length*per t := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length * _)]
        exact Nat.add_le_add (price x (ok x List.mem_cons_self)).1
          (ih fun y m => ok y (List.mem_cons_of_mem _ m))
    exact sum _ small
  · intro xs m
    exact (compact xs).lift id (fun _ h => Nat.le_trans h (price xs (small _ m)).2)
      (fun _ _ h => h)

theorem total {es : List (Row p w)} (h : Simple.Promise es) :
    let t := width es
    let S := 2^(Compact.size t)
    ((batches (tree es)).map fee).sum ≤ (tree es).nodes * (S*S) * 2 * per t := by
  intro t S
  have b := (Compact.costs h).2.2.1
  have a := (scheduled (tree es) (Simple.root h).2.2.2.1).2.1
  exact Nat.le_trans a (Nat.mul_le_mul_right _
    (Nat.le_trans b.offers (Nat.mul_le_mul_right _ b.requests)))

end URMBitRun.Graph.BatchProbe

#print axioms URMBitRun.Graph.BatchProbe.compact
#print axioms URMBitRun.Graph.BatchProbe.batches
#print axioms URMBitRun.Graph.BatchProbe.count
#print axioms URMBitRun.Graph.BatchProbe.aligned
#print axioms URMBitRun.Graph.BatchProbe.scheduled
#print axioms URMBitRun.Graph.BatchProbe.total
