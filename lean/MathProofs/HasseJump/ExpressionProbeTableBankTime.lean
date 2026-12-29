import MathProofs.HasseJump.ExpressionProbeTable

/-! # Cost of tag lists and initialization of the exchange table

Greedy initialization retains at most the scanned tags, even if the
terminal names repeat or exceed the order size. Later replacements
are filtered from a fixed directory of two tags per vertex.
-/

namespace HasseJump.Clique.Search.Probe.Table
open HasseTreedepth Param

variable {M : CostModel} {A : Type} [Code A] {Q : A → Input} {B : A → Bank}
  {T U : A → Tag} {N : A → ℕ} {f : Check}

theorem pts_orderSize (q : PTS M Q) : PTS M fun i => (Q i).1.code.N :=
  (q.fst'.comp pts_posetCode).comp pts_N

theorem pts_tags {X : A → List ℕ} (xs : PTS M X) : PTS M fun i => tags (X i) :=
  PTS.product' xs (PTS.const [false,true])

theorem pts_free (q : PTS M Q) : PTS M fun i => free (Q i) :=
  pts_tags (Numeric.pts_takeOut (PTS.range' (pts_orderSize q)) q.snd'.fst')

private theorem pts_same (t : PTS M T) (u : PTS M U) :
    PTS M fun i => same (T i) (U i) :=
  (PTS.eq' t.fst' u.fst').and' (pts_beqBool t.snd' u.snd')

theorem pts_drop (b : PTS M B) (t : PTS M T) :
    PTS M fun i => drop (B i) (T i) :=
  PTS.filter₂ (P := fun i u => !same u (T i)) b (pts_same PTS.snd (pts_up t)).not'

theorem pts_clip (n : PTS M N) (b : PTS M B) :
    PTS M fun i => clip (N i) (B i) := by
  have present : PTS M fun z : A × Tag => (B z.1).any (same z.2) :=
    pts_anyB (F := fun z : (A × Tag) × Tag => same z.1.2 z.2)
      (pts_up b) (pts_same PTS.fst.snd' PTS.snd)
  exact PTS.filter₂ (P := fun i t => (B i).any (same t))
    (pts_tags (PTS.range' n)) present

theorem clip_size (n : ℕ) (b : Bank) : csize (clip n b) ≤ csize (tags (List.range n)) := by
  unfold clip
  induction (tags (List.range n)) with
  | nil => exact le_rfl
  | cons t ts ih =>
    rw [List.filter_cons,csize_cons]
    split
    · rw [csize_cons]
      omega
    · omega

private theorem add_size (f : Check) (p : Poset) (xs : Bank) :
    csize (xs.foldl (add f p) []) ≤ csize xs := by
  induction xs using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton xs t ih =>
    have step (b : Bank) : csize (add f p b t) ≤ csize t + csize b + 1 := by
      unfold add
      cases f (p,b,t) with
      | false => exact le_rfl
      | true => exact (Nat.le_add_left (csize b) (csize t)).trans (Nat.le_succ _)
    have h := csize_append xs [t]
    rw [csize_cons,csize_nil] at h
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact (step (xs.foldl (add f p) [])).trans (by omega)

theorem pts_seed (hf : PTS M f) : PTS M (seed f) := by
  have step : PTS M fun z : Poset × Bank × Tag => add f z.1 z.2.1 z.2.2 :=
    PTS.cond' hf PTS.snd.fst' (PTS.cons' PTS.snd.snd' PTS.snd.fst')
  have items : PTS M fun q : Input => (tags q.2.2).reverse :=
    Frontier.pts_reverse (pts_tags PTS.snd.snd')
  unfold seed
  refine CountWord.pts_fold (add f) step PTS.fst (PTS.const []) items items.2 ?_
  intro q i _
  let xs := (tags q.2.2).reverse
  refine (add_size f q.1 (xs.take i)).trans ?_
  change csize (xs.take i) ≤ csize xs
  have h := csize_append (xs.take i) (xs.drop i)
  rw [List.take_append_drop] at h
  have := one_le_csize (xs.drop i)
  omega

end HasseJump.Clique.Search.Probe.Table
