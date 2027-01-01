import MathProofs.HasseJump.CountEmission

/-! # A polynomial log even for malformed input

The two popped frames move to the log, so their sizes are charged
only once. The only new data at a step are the sheet, copied twice,
the current offset and a constant amount of padding.
-/

namespace HasseJump.CountProgram.Postorder
open Guarded HasseTreedepth Param
open Frontier.Transfer.Traversal (pts_tail)

variable {K : Type} [Code K]

private def used (q : Journal K) := csize q.2.1 + csize q.2.2

private theorem pop_size (z : List (Frame K)) :
    csize z.tail.tail + csize (z.getD 1 (dummy K)) + csize (z.getD 0 (dummy K)) ≤
      csize z + 2*csize (dummy K) := by
  cases z with
  | nil =>
    change csize ([] : List (Frame K)) + csize (dummy K) + csize (dummy K) ≤ _
    omega
  | cons x xs =>
    cases xs with
    | nil =>
      change csize ([] : List (Frame K)) + csize (dummy K) + csize x ≤ csize [x] + _
      rw [csize_cons]
      omega
    | cons y ys =>
      change csize ys + csize y + csize x ≤ csize (x :: y :: ys) + _
      rw [csize_cons,csize_cons]
      omega

private theorem record_size (q : Journal K) (t : Sheet K) :
    used (record q t) ≤ used q + 2*q.1 + 2*csize t + 2*csize (dummy K) + 12 := by
  have pop := pop_size q.2.1
  unfold record
  cases t.1 <;> simp only [Bool.cond_false,Bool.cond_true,used,csize_cons,csize_prod,
    csize_nat] <;> omega

private def budget (K : Type) [Code K] (m : ℕ) := m * (6*m + 2*csize (dummy K) + 12) + 2

private theorem log_size (l : List (Sheet K)) :
    let q := l.foldl record (0,[],[])
    q.1 ≤ 2*csize l ∧ used q ≤ budget K (csize l) := by
  induction l using List.reverseRecOn with
  | nil =>
    simp only [List.foldl_nil,csize_nil,used,budget]
    omega
  | append_singleton l t ih =>
    let q := l.foldl record (0,[],[])
    obtain ⟨pos,space⟩ := ih
    have inc := csize_append l [t]
    rw [csize_cons,csize_nil] at inc
    have rows := (length_le_csize t.2.2.2).trans
      ((csize_snd_le t.2.2).trans ((csize_snd_le t.2).trans (csize_snd_le t)))
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    constructor
    · have eq : (record q t).1 = q.1 + 2*t.2.2.2.length := by
        unfold record
        cases t.1 <;> rfl
      rw [eq]
      change q.1 ≤ _ at pos
      omega
    · refine (record_size q t).trans ?_
      let m := csize (l ++ [t])
      have extra : csize l * (6*m + 2*csize (dummy K) + 12) + (6*m + 2*csize (dummy K) + 12) ≤
          m * (6*m + 2*csize (dummy K) + 12) := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by unfold m; omega)
      have mono := Nat.mul_le_mul_left (csize l)
        (show 6*csize l + 2*csize (dummy K) + 12 ≤ 6*m + 2*csize (dummy K) + 12 by unfold m; omega)
      change q.1 ≤ _ at pos
      change used q ≤ _ at space
      unfold budget at space ⊢
      unfold m at extra mono
      omega

variable {M : CostModel}

private theorem pts_record :
    PTS M fun q : Unit × Journal K × Sheet K => record q.2.1 q.2.2 := by
  have q : PTS M fun x : Unit × Journal K × Sheet K => x.2.1 := PTS.snd.fst'
  have t : PTS M fun x : Unit × Journal K × Sheet K => x.2.2 := PTS.snd.snd'
  have a := q.fst'.pair t
  have z := q.snd'.fst'
  have m := q.fst'.add ((PTS.const 2).mul (PTS.length' t.snd'.snd'.snd'))
  have leaf := m.pair ((PTS.cons' a z).pair
    (PTS.cons' (a.pair (PTS.const (dummy K,dummy K))) q.snd'.snd'))
  have kids := (PTS.getD' z (PTS.const 1) (dummy K)).pair (PTS.getD' z (PTS.const 0) (dummy K))
  have fork := m.pair ((PTS.cons' a (pts_tail (pts_tail z (dummy K)) (dummy K))).pair
    (PTS.cons' (a.pair kids) q.snd'.snd'))
  exact PTS.cond' t.fst' leaf fork

theorem pts_log : PTS M fun l : List (Sheet K) => l.foldl record (0,[],[]) := by
  have self : PolyIn (fun l : List (Sheet K) => csize l) csize := PolyIn.self
  have space : PolyIn (fun l : List (Sheet K) => budget K (csize l)) csize :=
    (self.mul ((((PolyIn.const 6).mul self).add
      (PolyIn.const (2*csize (dummy K)))).add (PolyIn.const 12))).add (PolyIn.const 2)
  refine CountWord.pts_fold (fun _ : Unit => @record K) (pts_record (K := K)) (PTS.const ())
    (PTS.const (0,[],[])) PTS.ident
    ((((PolyIn.const 2).mul self).add space).add (PolyIn.const 3)) ?_
  intro l i _
  let q := (l.take i).foldl record (0,[],[])
  have small : csize (l.take i) ≤ csize l := by
    have h := csize_append (l.take i) (l.drop i)
    rw [List.take_append_drop] at h
    have := one_le_csize (l.drop i)
    omega
  have mono : budget K (csize (l.take i)) ≤ budget K (csize l) :=
    Nat.add_le_add_right (Nat.mul_le_mul small (by omega)) 2
  obtain ⟨a,b⟩ := log_size (l.take i)
  change q.1 ≤ _ at a
  change csize q.2.1 + csize q.2.2 ≤ _ at b
  change q.1+1 + (csize q.2.1 + csize q.2.2 + 1) + 1 ≤ _
  omega

/-- Charge each action once after constructing the log. The layout can
be arbitrary, including sheets that pop an empty stack. -/
theorem pts_emitAll {A : Type} [Code A] (d : K) (leaf : A → Leaf K) (joinRows : Join K)
    (step : PTS M fun q : (A × Action K) × K =>
      instruction d (leaf q.1.1) joinRows q.1.2 q.2) :
    PTS M fun x : A × List (Sheet K) => emitAll d (leaf x.1) joinRows x.2 := by
  have u : PTS M fun q : A × Action K => q.2.1 := PTS.snd.fst'
  have part : PTS M fun q : A × Action K => block d (leaf q.1) joinRows q.2 :=
    pts_writes d (fun q : A × Action K => instruction d (leaf q.1) joinRows q.2)
      u.fst' u.snd'.snd'.snd'.snd' step
  have items : PTS M fun x : A × List (Sheet K) => x.2 := PTS.snd
  exact PTS.flatMap₂ (F := fun x : A × List (Sheet K) => block d (leaf x.1) joinRows)
    (Frontier.pts_reverse (items.comp pts_log).snd'.snd')
    ((PTS.fst.fst'.pair PTS.snd).comp part)

end HasseJump.CountProgram.Postorder

namespace HasseJump.CountProgram.Targets
open HasseTreedepth Param

variable {M : CostModel}

theorem pts_log : PTS M fun l : List Sheet => l.foldl record (0,[],[]) :=
  Postorder.pts_log

private theorem pts_instruction {A : Type} [Code A] {n : A → ℕ} {w : A → Weights}
    {u : A → Action} {x : A → Key}
    (hn : PTS M n) (hw : PTS M w) (hu : PTS M u) (hx : PTS M x) :
    PTS M fun a => instruction (n a) (w a) (u a) (x a) := by
  have t := hu.fst'.snd'
  have l := hu.snd'.fst'
  have r := hu.snd'.snd'
  have leaf := (hn.pair (hw.pair (t.snd'.fst'.pair
    (t.snd'.snd'.fst'.pair hx)))).comp pts_leafLine
  have fork := pts_joinLine t.snd'.snd'.fst' l.snd'.snd'.snd'.fst' r.snd'.snd'.snd'.fst'
    (pts_labelRows l.fst' l.snd'.snd'.snd'.snd') (pts_labelRows r.fst' r.snd'.snd'.snd'.snd') hx
  exact PTS.cond' t.fst' leaf fork

abbrev CompileInput := ℕ × Weights × Catalog

theorem pts_compile :
    PTS M fun q : CompileInput => compile q.1 q.2.1 q.2.2 := by
  have c : PTS M fun q : CompileInput => q.2.2 := PTS.snd.snd'
  have step : PTS M fun q : ((ℕ × Weights) × Action) × Key =>
      instruction q.1.1.1 q.1.1.2 q.1.2 q.2 :=
    pts_instruction PTS.fst.fst'.fst' PTS.fst.fst'.snd' PTS.fst.snd' PTS.snd
  have cost := Postorder.pts_emitAll emptyKey
    (fun z : ℕ × Weights => leafLine z.1 z.2) joinLine step
  have program := ((PTS.fst.pair PTS.snd.fst').pair c.snd'.snd').comp cost
  exact PTS.fst.pair (c.fst'.pair (program.pair c.snd'.fst'))

end HasseJump.CountProgram.Targets
