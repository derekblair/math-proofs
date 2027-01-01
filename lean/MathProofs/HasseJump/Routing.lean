import MathProofs.HasseJump.Transfer

/-! # Materializing routed matrices and charging leaf evaluation -/
namespace HasseJump.Frontier.Transfer
open Binary HasseTreedepth Param Certificate
variable {α : Type} [Code α] {M : CostModel}

def routeMatrix (g : Graph) (l : List ℕ) (left : Bool) : Graph :=
  (List.range g.length).map fun i =>
    (List.range (g.getD i []).length).map fun j =>
      entry g i j && (if left then Schedule.route l i j else !Schedule.route l i j)

theorem entry_route (g : Graph) (l : List ℕ) (left : Bool) (x y : ℕ) :
    entry (routeMatrix g l left) x y =
      (entry g x y && (if left then Schedule.route l x y else !Schedule.route l x y)) := by
  by_cases hx : x < g.length
  · unfold routeMatrix entry
    rw [getD_of_lt [] (by simp [hx]),List.getElem_map,List.getElem_range]
    by_cases hy : y < (g.getD x []).length
    · rw [getD_of_lt _ (by simp only [List.length_map,List.length_range]; exact hy),List.getElem_map,List.getElem_range]
    · rw [List.getD_eq_default _ false (by simp only [List.length_map,List.length_range]; exact Nat.le_of_not_lt hy), List.getD_eq_default _ false (Nat.le_of_not_lt hy)]
      rfl
  · simp [routeMatrix,entry,List.getD,hx]

theorem pts_route {G : α → Graph} {L : α → List ℕ} (g : PTS M G) (l : PTS M L)
    (left : Bool) : PTS M fun i => routeMatrix (G i) (L i) left := by
  have r : PTS M fun q : (α × ℕ) × ℕ => Schedule.route (L q.1.1) q.1.2 q.2 :=
    ((pts_member (pts_up (pts_up l)) PTS.fst.snd').and'
      (pts_member (pts_up (pts_up l)) PTS.snd)).of_eq fun _ => by simp [Schedule.route]
  have row := PTS.getD' (pts_up g) PTS.snd []
  have e := pts_entry (pts_up (pts_up g)) PTS.fst.snd' PTS.snd
  cases left
  · exact PTS.map₂ (PTS.range' (PTS.length' g))
      (PTS.map₂ (PTS.range' (PTS.length' row)) (e.and' r.not'))
  · exact PTS.map₂ (PTS.range' (PTS.length' g))
      (PTS.map₂ (PTS.range' (PTS.length' row)) (e.and' r))

abbrev LeafEnv := Matrix × List State × List ℕ

def push (p : LeafEnv) (t : Rows) (e : ℕ × ℕ) :=
  introduce (weight p.1 e) p.2.1 (p.2.2.idxOf e.1) (p.2.2.idxOf e.2) t

theorem fits_push (p : LeafEnv) (l : List (ℕ × ℕ)) {n m : ℕ} {t : Rows}
    (hu : csize p.2.1 ≤ n) (hw : csize p.1 + 2 ≤ m) (ht : Fits n m t) :
    Fits n (m+l.length) (l.foldl (push p) t) := by
  induction l generalizing m t with
  | nil => exact ht
  | cons e l ih =>
    rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm,List.foldl_cons]
    have h : (weight p.1 e).length ≤ csize p.1 + 2 :=
      (length_le_csize _).trans ((csize_getD_nil _ _).trans (Nat.succ_le_succ (csize_getD_nil _ _)))
    exact ih (Nat.le_succ_of_le hw) (fits_introduce hu ht (h.trans hw) _ _)

theorem pts_pushes : PTS M fun q : LeafEnv × Rows × List (ℕ × ℕ) =>
    q.2.2.foldl (push q.1) q.2.1 := by
  apply fold_cost (step := push)
  · exact pts_introduce (PTS.getD' (PTS.getD' PTS.fst.fst' PTS.snd.snd'.fst' [])
      PTS.snd.snd'.snd' []) PTS.fst.snd'.fst'
      (pts_idx PTS.fst.snd'.snd' PTS.snd.snd'.fst')
      (pts_idx PTS.fst.snd'.snd' PTS.snd.snd'.snd') PTS.snd.fst'
  intro q k hk
  have hu := (csize_fst_le q.1.2).trans ((csize_snd_le _).trans (csize_fst_le q))
  have ht := fits_input ((csize_fst_le q.2).trans (csize_snd_le q))
  have hw := (csize_fst_le q.1).trans (csize_fst_le q)
  have hl := (length_le_csize _).trans ((csize_snd_le q.2).trans (csize_snd_le q))
  apply (fits_push q.1 (q.2.2.take k) hu (Nat.add_le_add_right hw 2)
    (ht.mono (Nat.le_add_right _ 2))).mono
  rw [List.length_take]
  omega


theorem pts_leaf {W : α → Matrix} {G : α → Graph} {B : α → List ℕ} {N : α → ℕ}
    (w : PTS M W) (g : PTS M G) (b : PTS M B) (n : PTS M N)
    (h : ∀ i, Q (B i).length ≤ N i) :
    PTS M fun i => table (weight (W i)) (.tip (B i)) (entry (G i)) := by
  have st : PTS M fun i => (⟨((B i).length,N i),h i⟩ : StIn) :=
    ((PTS.length' b).pair n).recode fun _ => rfl
  have u := st.comp pts_statesP
  have es := PTS.filter₂ (P := fun i e => entry (G i) e.1 e.2) (PTS.product' b b) (pts_entry (pts_up g) PTS.snd.fst' PTS.snd.snd')
  refine (((w.pair (u.pair b)).pair ((pts_start u).pair (pts_reverse es))).comp pts_pushes).of_eq ?_
  intro i
  rw [table,List.foldr_eq_foldl_reverse]
  rfl

def routed (w : Matrix) : Schedule ℕ → Graph → Rows
  | .tip b,g => table (weight w) (.tip b) (entry g)
  | .fork b l s t,g =>
    let u := allStates b.length
    let codes := allCodes b.length
    let p := transfer b s.root codes u (start u) (routed w s (routeMatrix g l true))
    transfer b t.root codes u p (routed w t (routeMatrix g l false))

theorem routed_eq (w : Matrix) (s : Schedule ℕ) (g : Graph) :
    routed w s g = table (weight w) s (entry g) := by
  induction s generalizing g with
  | tip => rfl
  | fork b l s t ih jh =>
    have h (left : Bool) : entry (routeMatrix g l left) =
        fun x y => entry g x y && (if left then Schedule.route l x y else !Schedule.route l x y) :=
      funext fun x => funext fun y => entry_route g l left x y
    rw [routed,table]
    simp only [ih,jh,h]
    rfl

end HasseJump.Frontier.Transfer
