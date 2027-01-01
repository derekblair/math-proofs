import MathProofs.HasseJump.BagGrowthFold

/-! # Reading a feasible report on a promised question

The true width of the questioned order is at most one above its
budget. Consequently a report computed in FPT time at the true
width can be read in FPT time at the budget, even on a negative
instance. No optimality of the report is needed for this cost bound.
-/

namespace HasseJump.Frontier.Exact.Incidence.Coded.Growth
open HasseTreedepth Param Transfer.Traversal

variable {M : CostModel}

def Passes (solve : Poset → Solution) :=
  ∀ P, verdict P (solve P) = (true,true)

def compareWidth (solve : Poset → Solution) (q : Input) :=
  decide ((solve q.val.2.val).2.2.1 ≤ q.val.1)

theorem checked {solve : Poset → Solution} (pass : Passes solve) (P : Poset) :
    solutionBit P (solve P) = true := by
  have ok := pass P
  rw [verdict_eq] at ok
  exact (Prod.mk.inj ok).1

theorem pts_question : PTS M fun q : Input => q.val :=
  PTS.ident.recode fun _ => rfl

theorem comparison_time {solve : Poset → Solution}
    (pass : Passes solve) (cost : FPTComputable M jumpProblem solve) :
    ∃ b : ℕ → ℕ, ∃ t, M.Runs (compareWidth solve) t ∧
      PolyIn t (fun q => b q.val.1 + csize q) := by
  obtain ⟨u,run,f,e,lim⟩ := cost
  let b := fun k => Param.sup f (k+1)
  let scale := fun q : Input => b q.val.1 + csize q
  have raw : PolyIn (fun q : Input => csize q) scale :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have n : PolyIn (fun q : Input => q.val.2.val.code.N) scale :=
    raw.mono fun q => size_le q.val
  have work : PolyIn (fun q : Input => u q.val.2.val) scale := by
    refine ⟨1,e+1,fun q => ?_⟩
    have le : actual q.val.2 ≤ q.val.1+1 := (le_max_right _ _).trans (window q).2.2
    have fee : f (actual q.val.2) ≤ b q.val.1 := Param.le_sup f le
    have sz : q.val.2.val.code.N ≤ csize q := size_le q.val
    have left : f (actual q.val.2) ≤ scale q + 1 := fee.trans (by unfold scale; omega)
    have right : q.val.2.val.code.N+1 ≤ scale q + 1 := by unfold scale; omega
    rw [one_mul,pow_succ']
    exact (lim q.val.2.val).trans (Nat.mul_le_mul left (Nat.pow_le_pow_left right e))
  have small : PolyIn (fun q : Input => csize (solve q.val.2.val)) scale := by
    have sq := n.mul n
    have records := ((PolyIn.const 2).mul n).add (PolyIn.const 1)
    have row := (sq.add n).add (PolyIn.const 4)
    have total := (((records.mul row).add sq).add ((PolyIn.const 6).mul n)).add (PolyIn.const 10)
    exact total.mono fun q => solutionBit_size _ (checked pass q.val.2.val)
  have pre : PTS M fun q : Input => q.val.2.val := pts_question.comp pts_source
  have post : PTS M fun z : Input × Solution => decide (z.2.2.2.1 ≤ z.1.val.1) :=
    PTS.le' PTS.snd.snd'.snd'.fst' (PTS.fst.comp pts_question).fst'
  obtain ⟨i,copy⟩ := M.ident (α := Input)
  obtain ⟨_,prepare,hp⟩ := pre.1
  obtain ⟨_,read,hr⟩ := post.1
  have size : PolyIn (fun q : Input => csize (q,solve q.val.2.val)) scale :=
    (raw.add small).add (PolyIn.const 1)
  exact ⟨b, _, M.comp (f := fun q : Input => (q, solve q.val.2.val))
      (g := fun z : Input × Solution => decide (z.2.2.2.1 ≤ z.1.val.1))
      (M.pair copy (M.comp prepare run)) read,
    ((PolyIn.const i).add ((PolyIn.comp (f := id) hp raw).add work)).add
      (PolyIn.comp (f := fun q : Input => (q,solve q.val.2.val)) hr size)⟩

theorem budget_bound {A : Type} [Code A] {p : A → ℕ} {b : ℕ → ℕ} {t : A → ℕ}
    (cost : PolyIn t (fun q => b (p q) + csize q)) :
    ∃ f : ℕ → ℕ, ∃ e : ℕ, ∀ q, t q ≤ f (p q) * (csize q+1)^e := by
  obtain ⟨C,e,bound⟩ := cost
  refine ⟨fun k => C * (b k+1)^e,e,fun q => ?_⟩
  have base : b (p q) + csize q + 1 ≤ (b (p q)+1) * (csize q+1) := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one]; omega
  calc t q ≤ C * (b (p q) + csize q + 1)^e := bound q
    _ ≤ C * ((b (p q)+1) * (csize q+1))^e :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base e)
    _ = C * (b (p q)+1)^e * (csize q+1)^e := by rw [mul_pow,mul_assoc]

theorem problem_of_time {d : Input → Bool} {b : ℕ → ℕ} {t : Input → ℕ}
    (ok : Answers d) (run : M.Runs d t)
    (cost : PolyIn t (fun q => b q.val.1 + csize q)) : FPT M problem :=
  ⟨d,ok,t,run,budget_bound (p := fun q : Input => q.val.1) (b := b) cost⟩

end HasseJump.Frontier.Exact.Incidence.Coded.Growth
