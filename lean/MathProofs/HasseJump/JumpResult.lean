import MathProofs.HasseJump.AutomaticCost

/-! # Returning the jump number together with an optimal extension -/
namespace HasseJump.Frontier.Transfer.Traversal
open HasseTreedepth Param Binary Finset

/-- Count adjacent comparisons in a list of numerical indices. -/
def scanBumps (g : Graph) (l : List ℕ) :=
  ((List.range (l.length-1)).map fun i =>
    if entry g (l.getD i 0) (l.getD (i+1) 0) then 1 else 0).sum

theorem scanBumps_eq (g : Graph) (l : List ℕ) :
    scanBumps g l = bumps (fun i j => entry g i j) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [bumps_cons_cons,← ih]
      unfold scanBumps
      simp only [List.length_cons,Nat.add_sub_cancel]
      rw [List.range_succ_eq_map]
      simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def,
        List.getD_cons_zero,List.getD_cons_succ]

def report (x : Poset × List ℕ) : ℕ × List ℕ :=
  (x.2.length - 1 - scanBumps (rowsOf x.1.code.lt) x.2,x.2)

def jumpResult (p : Poset) := report (p,minimumJumps p)

theorem jumpResult_correct (p : Poset) :
    ∃ v ∈ minJumpExts (R := p.code.rel) univ,
      jumpResult p = (p.code.N - 1 - maxBumps (R := p.code.rel) univ,v.map Fin.val) := by
  obtain ⟨v,hv,eq⟩ := minimumJumps_correct p
  have same : bumps (fun i j => entry (rowsOf p.code.lt) i j) (v.map Fin.val) =
      bumps p.code.rel v := by
    refine bumps_map Fin.val (fun i _ j _ => ?_)
    simp only [entry_rowsOf p.code i.isLt j.isLt,PosetCode.rel]
  refine ⟨v,hv,?_⟩
  obtain ⟨ext,best⟩ := mem_minJumpExts.mp hv
  change ((minimumJumps p).length - 1 - scanBumps (rowsOf p.code.lt) (minimumJumps p),
    minimumJumps p) = _
  rw [eq,scanBumps_eq,same,best,List.length_map,length_isExt' (mem_exts.mp ext),
    card_univ,Fintype.card_fin]

theorem pts_report {M : CostModel} : PTS M report := by
  have l : PTS M fun x : Poset × List ℕ => x.2 := PTS.snd
  have g : PTS M fun x : Poset × List ℕ => rowsOf x.1.code.lt :=
    (PTS.fst.comp pts_posetCode).comp pts_rowsOf
  have len := (PTS.length' l).sub (PTS.const 1)
  have edge : PTS M fun q : (Poset × List ℕ) × ℕ =>
      entry (rowsOf q.1.1.code.lt) (q.1.2.getD q.2 0) (q.1.2.getD (q.2+1) 0) :=
    pts_entry (pts_up g) (PTS.getD' (pts_up l) PTS.snd 0)
      (PTS.getD' (pts_up l) (PTS.snd.add (PTS.const 1)) 0)
  have count := PTS.map₂ (F := fun (x : Poset × List ℕ) (i : ℕ) =>
    if entry (rowsOf x.1.code.lt) (x.2.getD i 0) (x.2.getD (i+1) 0) then 1 else 0)
    (PTS.range' len) (pts_switch edge (PTS.const 1) (PTS.const 0))
  exact (len.sub (PTS.sum' count)).pair l

theorem minimumJumps_size : PolyIn (fun p : Poset => csize (minimumJumps p))
    (fun p => p.code.N) := by
  refine ⟨1,2,fun p => ?_⟩
  obtain ⟨v,hv,eq⟩ := minimumJumps_correct p
  have len : (minimumJumps p).length = p.code.N := by
    rw [eq,List.length_map,length_isExt' (mem_exts.mp (mem_minJumpExts.mp hv).1),
      card_univ,Fintype.card_fin]
  have size : csize (minimumJumps p) ≤ listBudget p.code.N p.code.N := by
    apply listBudget_bound len.le
    intro x hx
    rw [eq] at hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact i.isLt
  exact size.trans (by unfold listBudget; nlinarith)

/-- Charge a final pass on the input and a small witness. Keep the witness
function abstract while rewriting the size of the pair. -/
private theorem postprocess {α β γ : Type} [Code α] [Code β] [Code γ] {M : CostModel}
    {f : α → β} {g : α × β → γ} {U D : α → ℕ}
    (run : ∃ t, M.Runs f t ∧ PolyIn t (fun x => U x + D x))
    (input : PolyIn csize D) (output : PolyIn (fun x => csize (f x)) D) (post : PTS M g) :
    ∃ t, M.Runs (fun x => g (x,f x)) t ∧ PolyIn t (fun x => U x + D x) := by
  obtain ⟨tr,r,pr⟩ := run
  obtain ⟨c,ident⟩ := M.ident (α := α)
  obtain ⟨ts,scan,ps⟩ := post.1
  have size : PolyIn (fun x => csize (x,f x)) D := by
    simp only [csize_prod]
    exact (input.add output).add (PolyIn.const 1)
  have d : PolyIn D (fun x => U x + D x) :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have cost := PolyIn.comp (f := fun x => (x,f x)) ps size
  exact ⟨_,M.comp (M.pair ident r) scan,
    ((PolyIn.const c).add pr).add (PolyIn.comp (f := fun x : α => x) cost d)⟩

private theorem minimumJumps_poly (M : CostModel) :
    ∃ t, M.Runs minimumJumps t ∧
      PolyIn t (fun p => Q (universeIndex (treewidth (HasseAdj p.code.rel))) + p.code.N) :=
  recovery_poly (M := M) (P := fun p : Poset => p)
    (W := fun p => units p.code.N) (D := fun p => p.code.N) PTS.ident
    ((pts_posetCode.comp pts_N).comp pts_units) polyIn_csize_posets

/-- The cost includes the final scan of the order matrix. -/
theorem jumpResult_time (M : CostModel) :
    ∃ (time : Poset → ℕ) (C E : ℕ), M.Runs jumpResult time ∧
      ∀ p, time p ≤ C * ((Q (universeIndex (treewidth (HasseAdj p.code.rel))) + 1) *
        (p.code.N + 1))^E :=
  product_time (F := jumpResult)
    (U := fun p => Q (universeIndex (treewidth (HasseAdj p.code.rel))))
    (D := fun p => p.code.N)
    (postprocess (f := minimumJumps) (g := report)
      (U := fun p => Q (universeIndex (treewidth (HasseAdj p.code.rel))))
      (D := fun p => p.code.N) (minimumJumps_poly M) polyIn_csize_posets
      minimumJumps_size pts_report)

/-- Value and witness, with the parameter dependence written out explicitly. -/
theorem jumpResult_bound (M : CostModel) :
    ∃ (time : Poset → ℕ) (C E : ℕ), M.Runs jumpResult time ∧
      ∀ p,
        let w := treewidth (HasseAdj p.code.rel)
        time p ≤ C * ((w+2)^(73*(w+1)) * (p.code.N+1))^E := by
  obtain ⟨time,C,E,run,h⟩ := jumpResult_time M
  exact ⟨time,C,E,run,fun p => (h p).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (width_factor _)) _))⟩

end HasseJump.Frontier.Transfer.Traversal
