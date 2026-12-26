import HasseGridLayout

/-! Two tables from one traversal. Each entry step sees the same
descending row and column counters for both outputs. -/
namespace HasseCounting.Stack.Layout
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {K : Type} [DecidableEq K]

theorem buildPair_runs {P P' Q Q' X Y : K} (h : [P,P',Q,Q',X,Y].Nodup)
    {entry : Flow K} {n e : ℕ} (A B : ℕ → ℕ → List Bool) {s : Store K}
    (hp : s P = unary n) (hp' : s P' = []) (hq : s Q = unary n) (hq' : s Q' = [])
    (hx : s X = []) (hy : s Y = [])
    (emit : ∀ p < n, ∀ q < n, ∀ c d a b : List Bool,
      RunsLE entry (s[P ↦ unary p][P' ↦ c][Q ↦ unary q][Q' ↦ d][X ↦ a][Y ↦ b])
        (s[P ↦ unary p][P' ↦ c][Q ↦ unary q][Q' ↦ d][X ↦ A q p ++ a][Y ↦ B q p ++ b]) e) :
    RunsLE (build P P' Q Q' entry) s (s[X ↦ table n n A][Y ↦ table n n B])
      (buildCost n n e) := by
  have ne := h
  nodup_ne ne
  let S := fun j : ℕ => s[P ↦ unary (n-j)][P' ↦ unary j]
    [X ↦ lastColumns n n A j][Y ↦ lastColumns n n B j]
  have outer := Grid.times_loop (I := P) (I' := P') (p := times Q Q' entry)
    (by assumption) n S (n*(e+1)+n+2) (fun _ _ => by simp [S,*])
    (fun _ _ => by simp [S,*]) ?_
  · have zero (f : ℕ → ℕ → List Bool) : lastColumns n n f 0 = [] := rfl
    have done (f : ℕ → ℕ → List Bool) : lastColumns n n f n = table n n f := by
      rw [table_eq]
      simp [lastColumns]
    refine outer.congr ?_ ?_ le_rfl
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
    have inner := Grid.times_loop (I := Q) (I' := Q') (p := entry) (by assumption)
      n T e (fun _ _ => by simp [T,*]) (fun _ _ => by simp [T,*]) ?_
    · refine inner.congr ?_ ?_ le_rfl
      · funext k
        simp only [S,T,zero]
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
      refine (emit col (by unfold col; omega) (n-i-1) (by omega) (unary (j+1))
        (unary (i+1)) (suffix A i) (suffix B i)).congr ?_ ?_ le_rfl
      · funext k
        simp only [T]
        chain_at k [P,P',Q,Q',X,Y]
      · funext k
        simp only [T,push,e2]
        chain_at k [P,P',Q,Q',X,Y]

end HasseCounting.Stack.Layout
