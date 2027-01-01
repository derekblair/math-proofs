import HasseGridLayout

/-! Two tables from one traversal. Each entry step sees the same
descending row and column counters for both outputs. -/
namespace HasseCounting.Stack.Layout
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {K : Type} [DecidableEq K]

theorem buildPair_visits {P P' Q Q' X Y : K} (h : [P,P',Q,Q',X,Y].Nodup)
    {entry : Flow K} {n : ℕ} {f : ℕ → ℕ → ℕ} (A B : ℕ → ℕ → List Bool) {s : Store K}
    (hp : s P = unary n) (hp' : s P' = []) (hq : s Q = unary n) (hq' : s Q' = [])
    (hx : s X = []) (hy : s Y = [])
    (emit : ∀ j < n, ∀ i < n,
      let p := n-j-1
      let q := n-i-1
      let a := lastSlots n A p i ++ lastColumns n n A j
      let b := lastSlots n B p i ++ lastColumns n n B j
      let v := s[P ↦ unary p][P' ↦ unary (j+1)][Q ↦ unary q][Q' ↦ unary (i+1)]
      Runs entry (v[X ↦ a][Y ↦ b]) (v[X ↦ A q p ++ a][Y ↦ B q p ++ b]) (f j i)) :
    Runs (build P P' Q Q' entry) s (s[X ↦ table n n A][Y ↦ table n n B])
      (visitTicks n n f) := by
  have ne := h
  nodup_ne ne
  let S := fun j : ℕ => s[P ↦ unary (n-j)][P' ↦ unary j]
    [X ↦ lastColumns n n A j][Y ↦ lastColumns n n B j]
  have outer := Grid.times_loop_exact (I := P) (I' := P') (p := times Q Q' entry)
    (by assumption) n S (columnTicks n f) (fun _ _ => by simp [S, *])
    (fun _ _ => by simp [S, *]) ?_
  · have zero (f : ℕ → ℕ → List Bool) : lastColumns n n f 0 = [] := rfl
    have done (f : ℕ → ℕ → List Bool) : lastColumns n n f n = table n n f := by
      rw [table_eq]
      simp [lastColumns]
    refine changeEnds outer ?_ ?_
    · funext k
      simp only [S,zero]
      chain_at k [P,P',X,Y]
    · funext k
      simp only [S,done]
      chain_at k [P,P',X,Y]
  · intro j hj
    let col := n-j-1
    let suffix := fun (f : ℕ → ℕ → List Bool) (i : ℕ) =>
      lastSlots n f col i ++ lastColumns n n f j
    let T := fun i : ℕ => s[P ↦ unary col][P' ↦ unary (j+1)][Q ↦ unary (n-i)][Q' ↦ unary i]
      [X ↦ suffix A i][Y ↦ suffix B i]
    have zero (f : ℕ → ℕ → List Bool) : suffix f 0 = lastColumns n n f j := rfl
    have done (f : ℕ → ℕ → List Bool) : suffix f n = lastColumns n n f (j+1) := by
      have eq : lastSlots n f col n = column n f col := by simp [lastSlots,column]
      unfold suffix
      rw [eq,lastColumns_succ n n f hj]
    have e1 : n-(j+1) = col := by unfold col; omega
    have inner := Grid.times_loop_exact (I := Q) (I' := Q') (p := entry) (by assumption)
      n T (f j) (fun _ _ => by simp [T, *]) (fun _ _ => by simp [T, *]) ?_
    · refine changeEnds inner ?_ ?_
      · funext k
        simp only [S,T,zero]
        unfold col
        chain_at k [P,P',Q,Q',X,Y]
      · funext k
        simp only [S,T,done,e1]
        chain_at k [P,P',Q,Q',X,Y]
    · intro i hi
      have e2 : n-(i+1) = n-i-1 := by omega
      have push (f : ℕ → ℕ → List Bool) :
          suffix f (i+1) = f (n-i-1) col ++ suffix f i := by
        unfold suffix
        rw [lastSlots_succ n f col hi,List.append_assoc]
      refine changeEnds (emit j hj i hi) ?_ ?_
      · funext k
        simp only [T]
        unfold suffix col
        chain_at k [P,P',Q,Q',X,Y]
      · funext k
        simp only [T,push,e2]
        unfold suffix col
        chain_at k [P,P',Q,Q',X,Y]

theorem buildPair_exact {P P' Q Q' X Y : K} (h : [P,P',Q,Q',X,Y].Nodup)
    {entry : Flow K} {n : ℕ} {e : ℕ → ℕ → ℕ} (A B : ℕ → ℕ → List Bool) {s : Store K}
    (hp : s P = unary n) (hp' : s P' = []) (hq : s Q = unary n) (hq' : s Q' = [])
    (hx : s X = []) (hy : s Y = [])
    (emit : ∀ p < n, ∀ q < n, ∀ c d a b : List Bool,
      Runs entry (s[P ↦ unary p][P' ↦ c][Q ↦ unary q][Q' ↦ d][X ↦ a][Y ↦ b])
        (s[P ↦ unary p][P' ↦ c][Q ↦ unary q][Q' ↦ d][X ↦ A q p ++ a][Y ↦ B q p ++ b]) (e q p)) :
    Runs (build P P' Q Q' entry) s (s[X ↦ table n n A][Y ↦ table n n B])
      (buildTicks n n e) := by
  refine buildPair_visits h (f := fun j i => e (n-i-1) (n-j-1)) A B hp hp' hq hq' hx hy ?_
  intro j hj i hi
  exact emit (n-j-1) (by omega) (n-i-1) (by omega) (unary (j+1)) (unary (i+1))
    (lastSlots n A (n-j-1) i ++ lastColumns n n A j)
    (lastSlots n B (n-j-1) i ++ lastColumns n n B j)

theorem buildPair_runs {P P' Q Q' X Y : K} (h : [P,P',Q,Q',X,Y].Nodup)
    {entry : Flow K} {n e : ℕ} (A B : ℕ → ℕ → List Bool) {s : Store K}
    (hp : s P = unary n) (hp' : s P' = []) (hq : s Q = unary n) (hq' : s Q' = [])
    (hx : s X = []) (hy : s Y = [])
    (emit : ∀ p < n, ∀ q < n, ∀ c d a b : List Bool,
      RunsLE entry (s[P ↦ unary p][P' ↦ c][Q ↦ unary q][Q' ↦ d][X ↦ a][Y ↦ b])
        (s[P ↦ unary p][P' ↦ c][Q ↦ unary q][Q' ↦ d][X ↦ A q p ++ a][Y ↦ B q p ++ b]) e) :
    RunsLE (build P P' Q Q' entry) s (s[X ↦ table n n A][Y ↦ table n n B])
      (buildCost n n e) := by
  have visits := fun (j : ℕ) (hj : j < n) (i : ℕ) (hi : i < n) =>
    emit (n-j-1) (by omega) (n-i-1) (by omega) (unary (j+1)) (unary (i+1))
      (lastSlots n A (n-j-1) i ++ lastColumns n n A j)
      (lastSlots n B (n-j-1) i ++ lastColumns n n B j)
  choose ticks le run using visits
  let f (j i : ℕ) := if h : j < n ∧ i < n then ticks j h.1 i h.2 else 0
  have tr := buildPair_visits h (entry := entry) (f := f) A B hp hp' hq hq' hx hy (fun j hj i hi => by
    simpa only [f,dite_eq_left (And.intro hj hi)] using run j hj i hi)
  exact tr.le (visitTicks_le fun j hj i hi => by
    simpa only [f,dite_eq_left (And.intro hj hi)] using le j hj i hi)

end HasseCounting.Stack.Layout
