import MathProofs.HasseJump.BinaryRun

/-! # Encoding priority bits and extracting the optimal incidence vector -/
namespace HasseJump.Binary
open HasseTreedepth Param Finset

variable {V : Type} [DecidableEq V]

def tag (l : List (V × V)) (e : V × V) (b : Word) : Word :=
  (l.map fun a => decide (e = a)) ++ b

theorem value_tag (w : V × V → Word) (l : List (V × V)) :
    (value ∘ fun e => tag l e (w e)) = refineWeights (value ∘ w) l := by
  funext e
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [Function.comp_apply, tag, List.map_cons, List.cons_append, value, refineWeights] at *
    rw [ih]
    by_cases h : e = a <;> simp [h, Nat.add_comm]

private theorem take_next (n : ℕ) (b : Word) :
    takeB (n+1) b = b.getD 0 false :: takeB n b.tail := by
  unfold takeB
  rw [List.range_succ_eq_map]
  cases b <;> simp [Function.comp_def, List.getD]

theorem extract [Fintype V] (w : V × V → ℕ) (l : List (V × V)) (T : V → V → Bool)
    (b : Word) (h : value b = selectionWeight (refineWeights w l) T) :
    takeB l.length b = l.map fun e => T e.1 e.2 := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    rw [weight_cons] at h
    rw [List.length_cons, take_next, List.map_cons]
    have hb : value b = (b.getD 0 false).toNat + 2 * value b.tail := by
      cases b <;> rfl
    rw [hb] at h
    congr 1
    · cases ht : T a.1 a.2 <;> cases he : b.getD 0 false <;> rw [he, ht] at h <;> simp at h <;> omega
    · apply ih
      cases ht : T a.1 a.2 <;> cases he : b.getD 0 false <;> rw [he, ht] at h <;> simp at h <;> omega

def recover [Fintype V] (w : V × V → Word) (lt : V → V → Prop) [DecidableRel lt]
    (l : List (V × V)) (v : V) (S : Schedule V) :=
  takeB l.length (compute (fun e => tag l e (w e)) allStates (coversB lt) v S)

theorem recover_correct [Fintype V] (w : V × V → Word) (lt : V → V → Prop)
    [DecidableRel lt] [IsStrictOrder V lt] (l : List (V × V)) {parent : V → Option V}
    {S : Schedule V} (hc : ∀ x y, coversB lt x y = true → Anc parent x y ∨ Anc parent y x)
    (hs : IsSched parent S) (v : V) :
    ∃ u ∈ exts lt univ, recover w lt l v S =
        (l.map fun e => selOf lt (posUnder u) e.1 e.2) ∧
      ∀ z ∈ exts lt univ, bumpWeight lt (value ∘ w) z ≤ bumpWeight lt (value ∘ w) u := by
  obtain ⟨u, hu, eq, best'⟩ := weightedRun_optimal (refineWeights (value ∘ w) l) hc hs v
  refine ⟨u, hu, ?_, fun z hz => weight_priority _ l _ _ ((best' z hz).trans_eq eq)⟩
  apply extract (value ∘ w)
  rw [value_compute, value_tag, eq]

abbrev Edge := ℕ × ℕ

theorem pts_tag {M : CostModel} :
    PTS M fun q : List Edge × Edge × Word => tag q.1 q.2.1 q.2.2 := by
  have h : PTS M fun q : (List Edge × Edge × Word) × Edge => decide (q.1.2.1 = q.2) := by
    refine ((PTS.eq' PTS.fst.snd'.fst'.fst' PTS.snd.fst').and'
      (PTS.eq' PTS.fst.snd'.fst'.snd' PTS.snd.snd')).of_eq fun q => ?_
    simp [Prod.ext_iff]
  exact PTS.append' (PTS.map₂ PTS.fst h) PTS.snd.snd'

theorem pts_extract {M : CostModel} :
    PTS M fun q : List Edge × Word => takeB q.1.length q.2 :=
  pts_takeB (PTS.length' PTS.fst) PTS.snd

/-- Build the row-major decision order from the vertex count. -/
theorem pts_decisions {M : CostModel} :
    PTS M fun n : ℕ => (List.range n).product (List.range n) := by
  have row : PTS M fun q : ℕ × ℕ => (List.range q.1).map fun j => (q.2, j) :=
    PTS.map₂ (PTS.range' PTS.fst) (PTS.fst.snd'.pair PTS.snd)
  exact (PTS.flatMap₂ PTS.range row).of_eq fun _ => rfl

def taggedMatrix (l : List Edge) (r : List (List Word)) :=
  l.map fun e => tag l e ((r.getD e.1 []).getD e.2 [])

theorem pts_taggedMatrix {M : CostModel} :
    PTS M fun q : ℕ × List (List Word) =>
      taggedMatrix ((List.range q.1).product (List.range q.1)) q.2 := by
  have l : PTS M fun q : ℕ × List (List Word) =>
      (List.range q.1).product (List.range q.1) := PTS.fst.comp pts_decisions
  exact PTS.map₂ l (((pts_up l).pair (PTS.snd.pair
    (PTS.getD' (PTS.getD' PTS.fst.snd' PTS.snd.fst' []) PTS.snd.snd' []))).comp pts_tag)

end HasseJump.Binary
