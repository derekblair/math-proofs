import HasseIndependentRoots

/-! The observer can reuse all root times for another order with the
same census. The machine continues to execute every interpolation. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def censusKey (I : Input) (d : Cut) := Loop.roundCensus I d.index

private theorem same_observation {α : Type} {f g : ℕ → Option α} (eq : f = g)
    (a : Reaches f) (b : Reaches g) : doubling f a = doubling g b := by
  subst g
  rfl

/-- Even across inputs the dimensions, census and node determine both
the time and the numerator word. -/
theorem oneRoot_congr {I J : Input} {d e : Cut} {t : ℕ}
    (h : (Exec.core I).length = (Exec.core J).length) (n : I.n = J.n)
    (key : censusKey I d = censusKey J e) (a : AtRoot I d t) (b : AtRoot J e t) :
    oneRoot I d t a = oneRoot J e t b := by
  have same : singleTrial I d t = singleTrial J e t := by
    unfold singleTrial
    unfold censusKey at key
    rw [h, n, key]
  have obs := same_observation same (single_reaches I d t a) (single_reaches J e t b)
  unfold oneRoot
  rw [obs]

private theorem same_log {I J : Input} {d e : Cut}
    (h : (Exec.core I).length = (Exec.core J).length) (n : I.n = J.n)
    (key : censusKey I d = censusKey J e) {ts us : List ℕ} (eq : ts = us)
    (a : ∀ t ∈ ts, AtRoot I d t) (b : ∀ t ∈ us, AtRoot J e t) :
    independentTimes I d ts a = independentTimes J e us b := by
  subst us
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [independentTimes, independentTimes, oneRoot_congr h n key
      (a t List.mem_cons_self) (b t List.mem_cons_self)]
    exact congrArg (List.cons _) (ih (fun u hu => a u (List.mem_cons_of_mem _ hu))
      (fun u hu => b u (List.mem_cons_of_mem _ hu)))

theorem perOrder_congr {I J : Input} {d e : Cut}
    (h : (Exec.core I).length = (Exec.core J).length) (n : I.n = J.n)
    (key : censusKey I d = censusKey J e) (a : Valid I d) (b : Valid J e)
    (pos : 0 < (Exec.core I).length) : perOrder I d = perOrder J e := by
  have pos' : 0 < (Exec.core J).length := h ▸ pos
  have same : (nodes I).reverse = (nodes J).reverse := by
    unfold nodes
    rw [h, n]
  rw [perOrder, perOrder, dite_eq_left (And.intro a pos), dite_eq_left (And.intro b pos')]
  exact congrArg List.sum (same_log h n key same
    (fun _ ht => ⟨a, pos, List.mem_reverse.mp ht⟩)
    (fun _ ht => ⟨b, pos', List.mem_reverse.mp ht⟩))

/-- A hit on the census saves an observation, never a charge. -/
def cachedRoots (I : Input) : List Cut → (List ℕ → Option ℕ) → ℕ
  | [], _ => 0
  | d :: ds, cache =>
    let xs := censusKey I d
    match cache xs with
    | some m => m + cachedRoots I ds cache
    | none =>
      let m := perOrder I d
      m + cachedRoots I ds (Function.update cache xs (some m))

theorem cachedRoots_eq (I : Input) (pos : 0 < (Exec.core I).length) (ds : List Cut)
    (cache : List ℕ → Option ℕ) (valid : ∀ d ∈ ds, Valid I d)
    (sound : ∀ e, Valid I e → ∀ m, cache (censusKey I e) = some m → m = perOrder I e) :
    cachedRoots I ds cache = (ds.map (perOrder I)).sum := by
  induction ds generalizing cache with
  | nil => rfl
  | cons d ds ih =>
    have a := valid d List.mem_cons_self
    have tail : ∀ e ∈ ds, Valid I e := fun e he => valid e (List.mem_cons_of_mem _ he)
    simp only [cachedRoots, List.map_cons, List.sum_cons]
    cases hit : cache (censusKey I d) with
    | some m =>
      change m + cachedRoots I ds cache = _
      rw [sound d a m hit, ih cache tail sound]
    | none =>
      change perOrder I d + cachedRoots I ds (Function.update cache (censusKey I d) (some (perOrder I d))) = _
      have covered : ∀ e, Valid I e → ∀ m,
          Function.update cache (censusKey I d) (some (perOrder I d)) (censusKey I e) = some m →
          m = perOrder I e := by
        intro e b m hm
        by_cases eq : censusKey I e = censusKey I d
        · rw [eq, Function.update_self] at hm
          exact (Option.some.inj hm).symm.trans (perOrder_congr rfl rfl eq.symm a b pos)
        · rw [Function.update_of_ne eq] at hm
          exact sound e b m hm
      rw [ih _ tail covered]

def recursiveTotal (I : Input) := cachedRoots I (automatic I).result.cuts (fun _ => none)

theorem census_times (I : Input) (pos : 0 < (Exec.core I).length)
    (lt : (Exec.core I).length < I.n) :
    let w := (automatic I).result
    (pairedLiteral I).result.last = outside w.last w.cuts + recursiveTotal I +
        (Exec.candidates I).card * sharedTicks (Exec.core I).length I.n ∧
    (adaptiveLiteral I).result.last =
      (pairedLiteral I).result.last + (Exec.candidates I).card * offset I := by
  have idx := ((canonical_iff I _).mp (automatic_proper I pos lt).1).1.1
  have valid : ∀ d ∈ (automatic I).result.cuts, Valid I d := by
    intro d hd
    have h : d.index ∈ (automatic I).result.cuts.map Cut.index := List.mem_map.mpr ⟨d, hd, rfl⟩
    rw [idx, Loop.indices, List.mem_filter, List.mem_range] at h
    exact h
  intro w
  rw [recursiveTotal, cachedRoots_eq I pos _ _ valid (by simp)]
  exact independent_times I pos lt

end HasseCounting.Stack.SampleSweep.Segment
