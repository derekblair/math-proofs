import MathProofs.HasseJump.CountTrace

/-! # Cost of recording the intermediate tables during a single traversal -/

namespace HasseJump.Frontier.Transfer.Traversal
open Binary (Matrix Graph)
open HasseTreedepth Param Transport

private theorem capture_size (s t : Store) :
    csize (capture s t) ≤ csize s + csize t + 20 := by
  let j := s.1.getD 0 (joinCode [])
  let r := t.2.getD 0 ([],[])
  have job : csize j ≤ csize s + 10 := by
    have hd : csize (joinCode []) ≤ 10 := by
      have := csize_bool_le false
      simp only [joinCode,csize_prod,csize_nil,csize_nat]
      omega
    exact (csize_getD_le _ _ _).trans (Nat.add_le_add (csize_fst_le s) hd)
  have g := (csize_snd_le j.2.2.2).trans ((csize_snd_le j.2.2).trans
    ((csize_snd_le j.2).trans ((csize_snd_le j).trans job)))
  have res : csize r ≤ csize t + 3 :=
    (csize_getD_le _ _ _).trans (Nat.add_le_add (csize_snd_le t) (le_refl 3))
  have tag := csize_bool_le j.1
  unfold capture
  split
  · change csize [(j.1,j.2.2.2.2,r)] ≤ _
    rw [csize_cons,csize_nil,csize_prod,csize_prod]
    omega
  · rw [csize_nil]
    omega

private theorem recorder_size (f : Store → Store) (s : Store) {n B : ℕ}
    (bound : ∀ i ≤ n, csize (f^[i] s) ≤ B) (i : ℕ) (hi : i ≤ n) :
    csize ((recordStep f)^[i] (s,[])) ≤ B + (1+n*(B+B+20)) + 1 := by
  have inv (k : ℕ) (hk : k ≤ n) :
      let q := (recordStep f)^[k] (s,[])
      q.1 = f^[k] s ∧ csize q.2 ≤ 1+k*(B+B+20) := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨eq,small⟩ := ih (by omega)
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      let q := (recordStep f)^[k] (s,[])
      refine ⟨congrArg f eq,?_⟩
      change csize (q.2 ++ capture q.1 (f q.1)) ≤ _
      have next := bound (k+1) hk
      rw [Function.iterate_succ_apply'] at next
      have len : csize (capture q.1 (f q.1)) ≤ B+B+20 := by
        rw [show q.1 = f^[k] s from eq]
        exact (capture_size _ _).trans
          (Nat.add_le_add_right (Nat.add_le_add (bound k (by omega)) next) 20)
      have add := csize_append q.2 (capture q.1 (f q.1))
      change csize q.2 ≤ _ at small
      rw [Nat.succ_mul]
      omega
  obtain ⟨eq,small⟩ := inv i hi
  have stack := (congrArg (fun a : Store => csize a) eq).le.trans (bound i hi)
  exact Nat.succ_le_succ (Nat.add_le_add stack
    (small.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) 1)))

variable {α : Type} [Code α] {M : CostModel}

theorem pts_capture : PTS M fun q : Store × Store => capture q.1 q.2 := by
  have src : PTS M fun q : Store × Store => q.1 := PTS.fst
  have dst : PTS M fun q : Store × Store => q.2 := PTS.snd
  have j := PTS.getD' src.fst' (PTS.const 0) (joinCode [])
  have r := PTS.getD' dst.snd' (PTS.const 0) ([],[])
  have done := PTS.lt' (PTS.length' dst.fst') (PTS.length' src.fst')
  exact PTS.ite done.1 (PTS.cons' (j.fst'.pair (j.snd'.snd'.snd'.snd'.pair r))
    (PTS.const [])) (PTS.const [])

private theorem pts_recordStep {F : α → Store → Store}
    (op : PTS M fun q : α × Store => F q.1 q.2) :
    PTS M fun q : α × Recorder × ℕ => recordStep (F q.1) q.2.1 := by
  have s : PTS M fun q : α × Recorder × ℕ => q.2.1.1 := PTS.snd.fst'.fst'
  have t := (PTS.fst.pair s).comp op
  exact t.pair (PTS.append' PTS.snd.fst'.snd' ((s.pair t).comp pts_capture))

/-- The accumulator bound is required only on real prefixes. Each tick
itself is polynomial even on arbitrary encoded stacks. -/
private theorem pts_record {F : α → Store → Store} {S : α → Store} {N B : α → ℕ}
    (op : PTS M fun q : α × Store => F q.1 q.2) (init : PTS M S) (steps : PTS M N)
    (pb : PolyIn B csize)
    (bound : ∀ a i, i ≤ N a → csize ((F a)^[i] (S a)) ≤ B a) :
    PTS M fun a => ((List.range (N a)).foldl
      (fun s _ => recordStep (F a) s) (S a,[])).2 := by
  have pn : PolyIn N csize := steps.2.mono fun _ => by simp
  have size := (pb.add ((PolyIn.const 1).add
    (pn.mul ((pb.add pb).add (PolyIn.const 20))))).add (PolyIn.const 1)
  refine (pts_foldl_gen (pts_recordStep (F := F) op) PTS.ident
    (init.pair (PTS.const ([] : List Event))) (PTS.range' steps) size ?_).snd'
  intro a i hi
  rw [List.length_range] at hi
  change csize (((List.range (N a)).take i).foldl
    (fun s _ => recordStep (F a) s) (S a,[])) ≤ _
  rw [fold_ticks,List.length_take,List.length_range,min_eq_left hi]
  exact recorder_size (F a) (S a) (bound a) i hi

theorem pts_journal {N T U : α → ℕ} {G : α → Graph} {W : α → Matrix}
    (n : PTS M N) (g : PTS M G) (t : PTS M T) (w : PTS M W) (u : PTS M U)
    (pad : ∀ a, Q (5*(T a+1)+1+1) ≤ U a) (shape : ∀ a, Shape (N a) (G a))
    (fits : ∀ a, ∃ f ≤ N a, (plan (List.range (N a)) (G a) (T a)).Fits (5*(T a+1)+1) f) :
    PTS M fun a => journal (N a) (G a) (T a) (W a) := by
  let F := fun a => tick (List.range (N a)) (G a) (T a+1) (W a)
  have k := t.add (PTS.const 1)
  have b := ((PTS.const 5).mul k).add (PTS.const 1)
  have op : PTS M fun q : α × Store => F q.1 q.2 :=
    pts_tick (pts_up (PTS.range' n)) (pts_up g) (pts_up k) (pts_up w) PTS.snd
      (fun _ => List.nodup_range) (pts_up u) (fun q => pad q.1)
  have pn : PolyIn N csize := n.2.mono fun _ => by simp
  have pb : PolyIn (fun a => 5*(T a+1)+1) csize := b.2.mono fun _ => by simp
  have pu : PolyIn (fun a => Q (5*(T a+1)+1+1)) csize :=
    u.2.mono fun a => (pad a).trans (by simp)
  refine pts_record (F := F) op (pts_beginStore n g)
    (((PTS.const 3).mul n).add (PTS.const 1)) (poly_store pn pb pu w.2) ?_
  intro a i hi
  obtain ⟨f,hf,fit⟩ := fits a
  exact prefix_size (W a) (shape a) fit hf hi

end HasseJump.Frontier.Transfer.Traversal
