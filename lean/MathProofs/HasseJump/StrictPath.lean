import MathProofs.HasseJump.RealizationCost

/-! # A strict reachability matrix from a numbered edge test

Both the expression decoder and the interval-star construction need
this scan. The flood may wait. The initial arc must be genuine.
-/

namespace HasseJump.StrictPath
open HasseTreedepth Param Refinement Relation

theorem path_iff {V : Type} [DecidableEq V] {xs : List V} (all : ∀ x, x ∈ xs)
    (bit : V → V → Bool) {R : V → V → Prop} (ok : ∀ x y, bit x y = true ↔ R x y)
    (x y : V) :
    (flood (fun i j => decide (i = j) || bit i j) xs y).any (bit x) = true ↔
      TransGen R x y := by
  let p := fun a b => decide (a = b) || bit a b
  have step (a b : V) : p a b = true ↔ a = b ∨ R a b := by
    simp only [p,Bool.or_eq_true,decide_eq_true_eq,ok]
  rw [List.any_eq_true]
  change (∃ z ∈ flood p xs y, bit x z = true) ↔ _
  simp only [flood_iff p xs all (by simp [p]),ok]
  constructor
  · rintro ⟨z,suffix,first⟩
    induction suffix with
    | refl => exact .single first
    | tail _ e ih =>
      rcases (step _ _).mp e with rfl | arc
      · exact ih
      · exact ih.tail arc
  · intro walk
    induction walk with
    | single e => exact ⟨_,.refl,e⟩
    | tail _ e ih =>
      obtain ⟨z,suffix,first⟩ := ih
      exact ⟨z,suffix.tail ((step _ _).mpr (.inr e)),first⟩

def cell (bit : ℕ → ℕ → Bool) (n x y : ℕ) :=
  (flood (fun i j => decide (i = j) || bit i j) (List.range n) y).any (bit x)

def matrix (bit : ℕ → ℕ → Bool) (n : ℕ) : PosetCode :=
  ⟨n,fun x y => cell bit n x.val y.val⟩

variable {n : ℕ}

private theorem map_flood (p : ℕ → ℕ → Bool) (l : List (Fin n)) (x : Fin n) :
    flood p (l.map Fin.val) x.val =
      (flood (fun a b => p a.val b.val) l x).map Fin.val := by
  unfold flood
  rw [List.foldl_map,show [x.val] = [x].map Fin.val from rfl]
  apply List.foldl_hom (List.map Fin.val)
  intro b _
  simp only [grow,List.filter_map,List.any_map,Function.comp_def]

theorem matrix_rel (bit : ℕ → ℕ → Bool) (x y : Fin n) :
    (matrix bit n).rel x y ↔ TransGen (fun i j : Fin n => bit i.val j.val = true) x y := by
  have same (i j : Fin n) : decide (i.val = j.val) = decide (i = j) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq,Fin.val_inj]
  change cell bit n x.val y.val = true ↔ _
  rw [cell,← List.map_coe_finRange_eq_range,map_flood,List.any_map]
  simp only [Function.comp_def,same]
  exact path_iff (xs := List.finRange n) (R := fun i j => bit i.val j.val = true)
    (by simp) (fun i j => bit i.val j.val)
    (fun _ _ => Iff.rfl) x y

variable {M : CostModel} {A : Type} [Code A] {R : A → ℕ → ℕ → Bool} {N X Y : A → ℕ}

theorem pts_cell (r : PTS M fun q : Args A => R q.1 q.2.1 q.2.2)
    (size : PTS M N) (x : PTS M X) (y : PTS M Y) :
    PTS M fun a => cell (R a) (N a) (X a) (Y a) := by
  have hop : PTS M fun q : Args A => decide (q.2.1 = q.2.2) || R q.1 q.2.1 q.2.2 :=
    (PTS.eq' PTS.snd.fst' PTS.snd.snd').or' r
  have region := pts_flood (p := fun a i j => decide (i = j) || R a i j)
    hop (PTS.range' size) y
  have first : PTS M fun q : A × ℕ => R q.1 (X q.1) q.2 :=
    (PTS.fst.pair ((pts_up x).pair PTS.snd)).comp r
  exact pts_anyB region first

theorem pts_matrix (r : PTS M fun q : Args A => R q.1 q.2.1 q.2.2) (size : PTS M N) :
    PTS M fun a => matrix (R a) (N a) := by
  have bit : PTS M fun q : Args (Args A) => R q.1.1 q.2.1 q.2.2 :=
    (PTS.fst.fst'.pair PTS.snd).comp r
  have read : PTS M fun q : Args A => cell (R q.1) (N q.1) q.2.1 q.2.2 :=
    pts_cell (R := fun q : Args A => R q.1) bit (pts_up size) PTS.snd.fst' PTS.snd.snd'
  have rows := PTS.matrixOf (rel := fun q : Args A =>
    cell (R q.1) (N q.1) q.2.1 q.2.2) (PTS.range' size) read.1
  refine rows.recode fun a => ?_
  change enc ((matrix (R a) (N a)).N,rowsOf (matrix (R a) (N a)).lt) =
    enc (Param.matrixOf (List.range (N a)) (cell (R a) (N a)))
  rw [rowsOf_eq_range (matrix (R a) (N a)).lt (cell (R a) (N a)) (fun _ _ => rfl),
    Param.matrixOf,List.length_range] <;> rfl

end HasseJump.StrictPath
