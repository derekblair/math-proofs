import MathProofs.HasseJump.TraversalCost

/-! # All numerical tables in order of completion

A finished visit or join removes one pending job. Splitting a visit adds
two pending jobs and an idle tick changes nothing. Read the old job tag
and routed matrix, but the new result. This works even for empty bags
and for children that happen to give identical results.
-/

namespace HasseJump.Frontier.Transfer.Traversal
open Binary (Matrix Graph)
open Transport

abbrev Event := Bool × Graph × Result

def capture (src dst : Store) : List Event :=
  let j := src.1.getD 0 (joinCode [])
  if dst.1.length < src.1.length then
    [(j.1,j.2.2.2.2,dst.2.getD 0 ([],[]))]
  else []

def postorder (w : Matrix) : Schedule ℕ → Graph → List Event
  | .tip b, g => [(true,g,answer w (.tip b) g)]
  | .fork b l s t, g =>
    postorder w s (routeMatrix g l true) ++ postorder w t (routeMatrix g l false) ++
      [(false,[],answer w (.fork b l s t) g)]

theorem postorder_length (w : Matrix) (s : Schedule ℕ) (g : Graph) {b f : ℕ}
    (fit : s.Fits b f) : (postorder w s g).length = 2*f+1 := by
  induction s generalizing g f with
  | tip a =>
    rw [Schedule.Fits] at fit
    simp only [postorder,fit.2,Nat.mul_zero,Nat.zero_add,List.length_cons,List.length_nil]
  | fork a l s t ih jh =>
    rw [Schedule.Fits] at fit
    obtain ⟨_,i,j,rfl,hi,hj⟩ := fit
    simp only [postorder,List.length_append,List.length_cons,List.length_nil,ih _ hi,jh _ hj]
    omega

section Segments
variable (xs : List ℕ) (F : Stacks → Stacks)

def observations (x : Stacks) (n : ℕ) : List Event :=
  (List.range n).flatMap fun i =>
    capture (encodeStacks xs (F^[i] x)) (encodeStacks xs (F^[i+1] x))

private theorem next_observation (x : Stacks) (n : ℕ) :
    observations xs F x (n+1) = observations xs F x n ++
      capture (encodeStacks xs (F^[n] x)) (encodeStacks xs (F (F^[n] x))) := by
  simp only [observations,List.range_succ,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,Function.iterate_succ_apply']

private theorem observations_add (x : Stacks) (m n : ℕ) :
    observations xs F x (m+n) =
      observations xs F x m ++ observations xs F (F^[m] x) n := by
  induction n with
  | zero => simp [observations]
  | succ n ih =>
    rw [show m + n.succ = m+n+1 from rfl,next_observation,ih,
      next_observation xs F (F^[m] x) n,List.append_assoc]
    have eq : F^[m+n] x = F^[n] (F^[m] x) := by
      rw [Nat.add_comm,Function.iterate_add_apply]
    rw [eq]

private def Records (n : ℕ) (x y : Stacks) (l : List Event) :=
  F^[n] x = y ∧ observations xs F x n = l

variable {xs F} {x y z : Stacks} {m n : ℕ} {l r : List Event}

private theorem Records.one (h : F x = y)
    (e : capture (encodeStacks xs x) (encodeStacks xs y) = l) :
    Records xs F 1 x y l := by
  refine ⟨h,?_⟩
  rw [next_observation xs F x 0]
  change [] ++ capture (encodeStacks xs x) (encodeStacks xs (F x)) = l
  rw [h]
  exact e

private theorem Records.append (a : Records xs F m x y l) (b : Records xs F n y z r) :
    Records xs F (m+n) x z (l ++ r) := by
  constructor
  · rw [Nat.add_comm,Function.iterate_add_apply,a.1,b.1]
  · rw [observations_add,a.1,a.2,b.2]

private theorem Records.pad (a : Records xs F m x y l) (idle : F y = y) (h : m ≤ n) :
    observations xs F x n = l := by
  have silent (k : ℕ) : observations xs F y k = [] := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [next_observation,ih,Function.iterate_fixed idle,idle]
      simp [capture]
  rw [← Nat.add_sub_of_le h,observations_add,a.1,a.2,silent,List.append_nil]

end Segments

abbrev Recorder := Store × List Event

def recordStep (f : Store → Store) (s : Recorder) : Recorder :=
  let next := f s.1
  (next,s.2 ++ capture s.1 next)

private theorem record_simulation (xs : List ℕ) (x : Stacks)
    (f : Store → Store) (F : Stacks → Stacks)
    (sim : ∀ i, f^[i] (encodeStacks xs x) = encodeStacks xs (F^[i] x)) (n : ℕ) :
    (recordStep f)^[n] (encodeStacks xs x,[]) =
      (encodeStacks xs (F^[n] x),observations xs F x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ticked : f (encodeStacks xs (F^[n] x)) = encodeStacks xs (F (F^[n] x)) := by
      have e := sim (n+1)
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',sim n] at e
      exact e
    rw [Function.iterate_succ_apply',ih,next_observation,Function.iterate_succ_apply']
    exact congrArg (fun s => (s,observations xs F x n ++ capture (encodeStacks xs (F^[n] x)) s))
      ticked

open Job
variable (xs : List ℕ) (g : Graph) (k : ℕ) (w : Matrix)

private theorem visit_records (h : ℕ) (D B : Finset ℕ) (H : Graph) (a : List Job)
    (v : List Result) {b f : ℕ} (hs : (indexed xs g k h D B).Fits b f) :
    Records xs (step xs g k w) (3*f+1) (visit h D B H :: a,v)
      (a,answer w (indexed xs g k h D B) H :: v) (postorder w (indexed xs g k h D B) H) := by
  induction h generalizing D B H a v f with
  | zero =>
    rw [indexed,Schedule.Fits] at hs
    rw [hs.2,indexed]
    exact Records.one rfl (by simp [capture,encodeStacks,encodeJob,visitCode,postorder])
  | succ h ih =>
    rw [indexed] at hs ⊢
    by_cases small : D.card ≤ 5*k+1
    · rw [ite_eq_left small,Schedule.Fits] at hs
      rw [ite_eq_left small,hs.2]
      exact Records.one (by rw [step,ite_eq_left small])
        (by simp [capture,encodeStacks,encodeJob,visitCode,postorder])
    rw [ite_eq_right small] at hs ⊢
    let q := decodePair (forkSplit xs g k (listing xs D) (listing xs B))
    let T := D ∩ q.1
    let X := marks xs k D B ∪ T
    let L := q.2 ∪ T
    let R := ((D \ q.1) \ q.2) ∪ T
    let l := listing xs L
    let c := listing xs X
    let A := indexed xs g k h L (L ∩ X)
    let C := indexed xs g k h R (R ∩ X)
    let U := routeMatrix H l true
    let V := routeMatrix H l false
    change (Schedule.fork c l A C).Fits b f at hs
    rw [Schedule.Fits] at hs
    obtain ⟨_,i,j,rfl,hi,hj⟩ := hs
    let rest := visit h R (R ∩ X) V :: Job.join c :: a
    have first : Records xs (step xs g k w) 1
        (visit (h+1) D B H :: a,v) (visit h L (L ∩ X) U :: rest,v) [] :=
      Records.one (by rw [step,ite_eq_right small]) (by
        have hlen : ¬a.length + 1 + 1 + 1 < a.length + 1 := by omega
        simp only [capture,encodeStacks,List.length_map,rest,List.length_cons,ite_eq_right hlen])
    have left := ih L (L ∩ X) U rest v hi
    have right := ih R (R ∩ X) V (Job.join c :: a) (answer w A U :: v) hj
    have last : Records xs (step xs g k w) 1
        (Job.join c :: a,answer w C V :: answer w A U :: v)
        (a,answer w (.fork c l A C) H :: v) [(false,[],answer w (.fork c l A C) H)] :=
      Records.one rfl (by simp [capture,encodeStacks,encodeJob,joinCode])
    rw [show 3*(i+j+1)+1 = 1+(3*i+1)+(3*j+1)+1 by omega]
    exact ((first.append left).append right).append last

theorem observations_plan {b f : ℕ} (hs : (plan xs g k).Fits b f) (hf : f ≤ xs.length) :
    observations xs (step xs g (k+1) w) (initial xs g) (3*xs.length+1) =
      postorder w (plan xs g k) g := by
  have run := visit_records xs g (k+1) w xs.length xs.toFinset ∅ g [] [] (b := b) (f := f) hs
  exact run.pad rfl (by omega)

def journal (n : ℕ) (G : Graph) (t : ℕ) (W : Matrix) : List Event :=
  let op := recordStep (tick (List.range n) G (t+1) W)
  ((List.range (3*n+1)).foldl (fun s _ => op s) (beginStore n G,[])).2

theorem journal_eq {n t f : ℕ} {G : Graph} (W : Matrix) (shape : Shape n G)
    (fit : (plan (List.range n) G t).Fits (5*(t+1)+1) f) (hf : f ≤ n) :
    journal n G t W = postorder W (plan (List.range n) G t) G := by
  have e := record_simulation (List.range n) (initial (List.range n) G)
    (tick (List.range n) G (t+1) W) (step (List.range n) G (t+1) W)
    (fun i => (simulate _ _ _ _ List.nodup_range _ (ready_initial shape fit) i).1)
    (3*n+1)
  have out := observations_plan (List.range n) G t W fit (by simpa using hf)
  rw [List.length_range] at out
  simp only [journal,fold_ticks,List.length_range,← encode_initial,e,out]

end HasseJump.Frontier.Transfer.Traversal
