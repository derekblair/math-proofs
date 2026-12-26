import MathProofs.HasseJump.CountEmission

/-! # A polynomial log even for malformed input

The two popped frames move to the log, so their sizes are charged
only once. The only new data at a step are the sheet, copied twice,
the current offset and a constant amount of padding.
-/

namespace HasseJump.CountProgram.Targets
open Guarded HasseTreedepth Param
open Frontier.Transfer.Traversal (pts_tail)

private def used (q : Journal) := csize q.2.1 + csize q.2.2

private theorem pop_size (z : List Frame) :
    csize z.tail.tail + csize (z.getD 1 dummy) + csize (z.getD 0 dummy) ≤
      csize z + 2*csize dummy := by
  cases z with
  | nil =>
    change csize ([] : List Frame) + csize dummy + csize dummy ≤ _
    omega
  | cons x xs =>
    cases xs with
    | nil =>
      change csize ([] : List Frame) + csize dummy + csize x ≤ csize [x] + _
      rw [csize_cons]
      omega
    | cons y ys =>
      change csize ys + csize y + csize x ≤ csize (x :: y :: ys) + _
      rw [csize_cons,csize_cons]
      omega

private theorem record_size (q : Journal) (t : Sheet) :
    used (record q t) ≤ used q + 2*q.1 + 2*csize t + 2*csize dummy + 12 := by
  have pop := pop_size q.2.1
  unfold record
  cases t.1 <;> simp only [Bool.cond_false,Bool.cond_true,used,csize_cons,csize_prod,
    csize_nat] <;> omega

private def budget (m : ℕ) := m * (6*m + 2*csize dummy + 12) + 2

private theorem log_size (l : List Sheet) :
    let q := l.foldl record (0,[],[])
    q.1 ≤ 2*csize l ∧ used q ≤ budget (csize l) := by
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
      omega
    · refine (record_size q t).trans ?_
      let m := csize (l ++ [t])
      have extra : csize l * (6*m + 2*csize dummy + 12) + (6*m + 2*csize dummy + 12) ≤
          m * (6*m + 2*csize dummy + 12) := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by unfold m; omega)
      have mono := Nat.mul_le_mul_left (csize l)
        (show 6*csize l + 2*csize dummy + 12 ≤ 6*m + 2*csize dummy + 12 by unfold m; omega)
      change q.1 ≤ _ at pos
      change used q ≤ _ at space
      unfold budget at space ⊢
      unfold m at extra mono
      omega

variable {M : CostModel}

private theorem pts_record :
    PTS M fun q : Unit × Journal × Sheet => record q.2.1 q.2.2 := by
  have q : PTS M fun x : Unit × Journal × Sheet => x.2.1 := PTS.snd.fst'
  have t : PTS M fun x : Unit × Journal × Sheet => x.2.2 := PTS.snd.snd'
  have a := q.fst'.pair t
  have z := q.snd'.fst'
  have m := q.fst'.add ((PTS.const 2).mul (PTS.length' t.snd'.snd'.snd'))
  have leaf := m.pair ((PTS.cons' a z).pair
    (PTS.cons' (a.pair (PTS.const (dummy,dummy))) q.snd'.snd'))
  have kids := (PTS.getD' z (PTS.const 1) dummy).pair (PTS.getD' z (PTS.const 0) dummy)
  have fork := m.pair ((PTS.cons' a (pts_tail (pts_tail z dummy) dummy)).pair
    (PTS.cons' (a.pair kids) q.snd'.snd'))
  exact PTS.cond' t.fst' leaf fork

theorem pts_log : PTS M fun l : List Sheet => l.foldl record (0,[],[]) := by
  have self : PolyIn (fun l : List Sheet => csize l) csize := PolyIn.self
  have space : PolyIn (fun l : List Sheet => budget (csize l)) csize :=
    (self.mul ((((PolyIn.const 6).mul self).add
      (PolyIn.const (2*csize dummy))).add (PolyIn.const 12))).add (PolyIn.const 2)
  refine CountWord.pts_fold (fun _ : Unit => record) pts_record (PTS.const ())
    (PTS.const (0,[],[])) PTS.ident
    ((((PolyIn.const 2).mul self).add space).add (PolyIn.const 3)) ?_
  intro l i _
  let q := (l.take i).foldl record (0,[],[])
  have small : csize (l.take i) ≤ csize l := by
    have h := csize_append (l.take i) (l.drop i)
    rw [List.take_append_drop] at h
    have := one_le_csize (l.drop i)
    omega
  have mono : budget (csize (l.take i)) ≤ budget (csize l) :=
    Nat.add_le_add_right (Nat.mul_le_mul small (by omega)) 2
  obtain ⟨a,b⟩ := log_size (l.take i)
  change q.1 ≤ _ at a
  change csize q.2.1 + csize q.2.2 ≤ _ at b
  change q.1+1 + (csize q.2.1 + csize q.2.2 + 1) + 1 ≤ _
  omega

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

private theorem pts_block :
    PTS M fun q : ℕ × Weights × Action => block q.1 q.2.1 q.2.2 := by
  have a : PTS M fun q : ℕ × Weights × Action => q.2.2.1 := PTS.snd.snd'.fst'
  exact pts_writes (fun q : ℕ × Weights × Action => instruction q.1 q.2.1 q.2.2)
    a.fst' a.snd'.snd'.snd'.snd'
    (pts_instruction PTS.fst.fst' PTS.fst.snd'.fst' PTS.fst.snd'.snd' PTS.snd)

abbrev CompileInput := ℕ × Weights × Catalog

theorem pts_compile :
    PTS M fun q : CompileInput => compile q.1 q.2.1 q.2.2 := by
  have c : PTS M fun q : CompileInput => q.2.2 := PTS.snd.snd'
  have actions := Frontier.pts_reverse (c.snd'.snd'.comp pts_log).snd'.snd'
  have program := PTS.flatMap₂ (F := fun (q : CompileInput) u => block q.1 q.2.1 u)
    actions ((PTS.fst.fst'.pair (PTS.fst.snd'.fst'.pair PTS.snd)).comp pts_block)
  exact PTS.fst.pair (c.fst'.pair (program.pair c.snd'.fst'))

end HasseJump.CountProgram.Targets
