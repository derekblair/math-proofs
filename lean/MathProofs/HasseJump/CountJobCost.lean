import MathProofs.HasseJump.CountLimits

/-! # Size of the generated job and arithmetic cost at Hasse treewidth

Width is used only in the estimate. Generation time remains a hypothesis
in the indexing theorem. Its output size is proved here.
-/

namespace HasseJump.CountProgram.Builder
open Sheets HasseTreedepth Param
open Frontier.Transfer (listBudget listBudget_bound)
open Binary (Word)
noncomputable section

theorem Bounded.size {p : Plan} {m s : ℕ} (ok : Bounded p m) (len : p.length ≤ s) :
    csize p ≤ listBudget s (listBudget m (2*s+5)) := by
  apply listBudget_bound len
  intro l hl
  obtain ⟨short,entries⟩ := ok l hl
  apply listBudget_bound short
  intro e he
  obtain ⟨i,j⟩ := entries e he
  change e.1 + 1 + (e.2 + 1) + 1 ≤ 2*s+5
  omega

theorem flag_size {p : Plan} {s a : ℕ} (len : p.length ≤ s)
    (xs : List Row) (small : xs.length ≤ a) (i : Row → Names) (f : Row → Bool) :
    csize (xs.map fun r => (addr p (i r).1,f r)) ≤ listBudget a (s+5) := by
  apply listBudget_bound (by rw [List.length_map]; exact small)
  intro e he
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp he
  rw [csize_prod,csize_nat,addr]
  have := csize_bool_le (f r)
  omega

def budget (n k : ℕ) :=
  let a := capacity k
  let s := lines n a
  (n+1) + (listBudget s (listBudget (operands a) (2*s+5)) + listBudget a (s+5) + 1) + 1

def bagBound (P : Poset) := 5*(treewidth (HasseAdj P.code.rel)+1)+1

def jobBudget (P : Poset) := budget P.code.N (bagBound P)

theorem job_size (P : Poset) (v : Weight (Fin P.code.N))
    (d : PrefixRank.Decisions (Fin P.code.N × Fin P.code.N)) :
    csize (job P v d) ≤ jobBudget P := by
  obtain ⟨hg,n,hn,h⟩ := selected_size P
  let k := bagBound P
  let C := coversB P.code.rel
  let b := assemble (fixes d) v (selected P) C []
  have bk : 5*(Frontier.Transfer.Traversal.guess P.code+1)+1 ≤ k := by
    unfold k bagBound
    omega
  have empty : Bounded [] (operands (capacity k)) := by simp [Bounded]
  obtain ⟨ok,sz⟩ := assemble_bounds (fixes d) v (selected P) C [] h bk empty
  have len : b.1.length ≤ lines P.code.N (capacity k) := by
    rw [List.length_nil,Nat.zero_add] at sz
    exact sz.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega)))
  have root := layout_length v (selected P) C ((root_size h).trans bk)
  have prog := ok.size len
  simp only [job,jobBudget,budget,csize_prod,csize_nat]
  refine Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add prog ?_) 1) _) 1
  classical
  exact flag_size len (layout v (selected P) C) root b.2
    (fun r => decide (r.2 = (baseline P v : ℤ) ∧ outside C d))

/-- The same evaluator works for all signed weight functions, all decision
lists and all posets. Timing starts at the generated job. -/
theorem reply_time (M : CostModel) :
    ∃ (t : Job → ℕ) (C e : ℕ), M.Runs reply t ∧
      ∀ (P : Poset) (v : Weight (Fin P.code.N)) d,
        t (job P v d) ≤ C * (jobBudget P + 1)^e := by
  obtain ⟨t,run,C,e,bound⟩ := (pts_reply (M := M)).1
  exact ⟨t,C,e,run,fun P v d => (bound _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (job_size P v d)) _))⟩

/-- The only per-prefix machine premise concerns constructing this specific
job. No size promise, arithmetic oracle or separate counter is required. -/
theorem index_time {A : Type} [Code A] {M : CostModel}
    (P : A → Poset) (v : ∀ x, Weight (Fin (P x).code.N))
    {mode : A → Bool} {arg : A → Word} {τ : A × Word → ℕ} {T : A → ℕ}
    (n : PTS M fun x => (P x).code.N) (b : PTS M mode) (a : PTS M arg)
    (gen : M.Runs (fun q : A × Word => make (P q.1) (v q.1) q.2) τ)
    (time : ∀ x (u : Word), u.length ≤ (P x).code.N * (P x).code.N → τ (x,u) ≤ T x) :
    ∃ (overhead : A → ℕ) (C e : ℕ), PolyIn overhead csize ∧
      M.Runs (fun x => walk (P x).code.N (make (P x) (v x)) (mode x) (arg x))
        (fun x => overhead x + ((P x).code.N * (P x).code.N) *
          (T x + C * (jobBudget (P x) + 1)^e)) := by
  apply walk_time (T := T) (B := fun x => jobBudget (P x)) n b a gen
  intro x u hu
  exact ⟨rfl,time x u hu,job_size (P x) (v x) _⟩

end
end HasseJump.CountProgram.Builder
