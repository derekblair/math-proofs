import MathProofs.HasseJump.GuessCost

/-! # Recovery parameterized by the actual Hasse treewidth

Neither executable takes a width bound or a decomposition. The common cost
proof allows a polynomial-time input map so that forming the unit weights
for the unweighted problem is charged too.
-/
namespace HasseJump.Frontier.Transfer.Traversal
open HasseTreedepth Param Binary Finset

private theorem guess_budget (p : Poset) :
    let t := guess p.code
    let u := Q (universeIndex (treewidth (HasseAdj p.code.rel)))
    Q (universeIndex t) ≤ u ∧ trialBudget t ≤ u ∧ t ≤ u := by
  have ix : universeIndex (guess p.code) ≤ universeIndex (treewidth (HasseAdj p.code.rel)) := by
    have := (guess_spec p).1
    unfold universeIndex
    omega
  have small (t : ℕ) : trialBudget t ≤ Q (universeIndex t) := by
    rw [universeIndex,← allowance_eq]
    exact (padding (t+1) (Nat.zero_le _)).1
  have large (t : ℕ) : t ≤ Q (universeIndex t) :=
    le_trans (by unfold universeIndex; omega) (le_Q (universeIndex t))
  exact ⟨Q_mono ix,(small _).trans (Q_mono ix),(large _).trans (Q_mono ix)⟩

/-- Charge the input maps, search, packaging the accepted input, and the
final traversal. The proof field of the accepted input has no code. -/
theorem accepted_poly {α β : Type} [Code α] [Code β] {M : CostModel}
    {out : Input → β}
    (run : ∃ time, M.Runs out time ∧
      PolyIn time (fun x => Q (universeIndex x.val.2.1) + csize x))
    {P : α → Poset} {W : α → Matrix} {D : α → ℕ}
    (p : PTS M P) (w : PTS M W) (size : PolyIn csize D) :
    ∃ time, M.Runs (fun x => out (selectInput (P x) (W x))) time ∧
      PolyIn time (fun x => Q (universeIndex (treewidth (HasseAdj (P x).code.rel))) + D x) := by
  obtain ⟨tp,rp,hp⟩ := p.1
  obtain ⟨tw,rwgt,hw⟩ := w.1
  obtain ⟨tg,rg,hg⟩ := guess_time M
  obtain ⟨ts,rs,hs⟩ := run
  let pack := fun x => selectInput (P x) (W x)
  have build := M.recode (M.pair rp (M.pair (M.comp rp rg) rwgt)) (g := pack) fun _ => rfl
  let s := fun x => Q (universeIndex (treewidth (HasseAdj (P x).code.rel))) + D x
  have self : PolyIn s s := PolyIn.self
  have d : PolyIn D s := self.mono fun _ => Nat.le_add_left _ _
  have data := PolyIn.comp (f := fun x : α => x) size d
  have order := PolyIn.comp (f := fun x : α => x) p.2 data
  have weights := PolyIn.comp (f := fun x : α => x) w.2 data
  have search : PolyIn (fun x => tg (P x)) s := by
    refine PolyIn.comp (f := P) hg (((self.add self).add order).mono fun x => ?_)
    obtain ⟨_,trial,index⟩ := guess_budget (P x)
    unfold s
    omega
  have traversal : PolyIn (fun x => ts (pack x)) s := by
    refine PolyIn.comp (f := pack) hs
      (((((self.add order).add self).add weights).add (PolyIn.const 3)).mono fun x => ?_)
    change Q (universeIndex (guess (P x).code)) +
      csize (P x,guess (P x).code,W x) ≤ _
    obtain ⟨univBound,_,index⟩ := guess_budget (P x)
    simp only [csize_prod,csize_nat,s]
    omega
  have init := PolyIn.comp (f := fun x : α => x) hp data
  have raw := PolyIn.comp (f := fun x : α => x) hw data
  exact ⟨_,M.comp build rs,(init.add ((init.add search).add raw)).add traversal⟩

theorem recovery_poly {α : Type} [Code α] {M : CostModel}
    {P : α → Poset} {W : α → Matrix} {D : α → ℕ}
    (p : PTS M P) (w : PTS M W) (size : PolyIn csize D) :
    ∃ time, M.Runs (fun x => automatic (P x) (W x)) time ∧
      PolyIn time (fun x => Q (universeIndex (treewidth (HasseAdj (P x).code.rel))) + D x) :=
  accepted_poly (solve_time M) p w size

theorem product_time {α β : Type} [Code α] [Code β] {M : CostModel}
    {F : α → β} {U D : α → ℕ}
    (h : ∃ time, M.Runs F time ∧ PolyIn time (fun x => U x + D x)) :
    ∃ (time : α → ℕ) (C E : ℕ), M.Runs F time ∧
      ∀ x, time x ≤ C * ((U x + 1) * (D x + 1))^E := by
  obtain ⟨time,run,C,E,bound⟩ := h
  refine ⟨time,C,E,run,fun x => (bound x).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))⟩
  change U x + D x + 1 ≤ (U x + 1) * (D x + 1)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
  omega

theorem recovery_time {α : Type} [Code α] {M : CostModel}
    {P : α → Poset} {W : α → Matrix} {D : α → ℕ}
    (p : PTS M P) (w : PTS M W) (size : PolyIn csize D) :
    ∃ (time : α → ℕ) (C E : ℕ), M.Runs (fun x => automatic (P x) (W x)) time ∧
      ∀ x, time x ≤ C * ((Q (universeIndex (treewidth (HasseAdj (P x).code.rel))) + 1) *
        (D x + 1))^E :=
  product_time (recovery_poly p w size)

/-- A power of w+2 with exponent linear in w, also at width zero. -/
theorem width_factor (w : ℕ) :
    Q (universeIndex w) + 1 ≤ (w+2)^(73*(w+1)) := by
  let i := universeIndex w
  have base : i + 4 ≤ (w+2)^4 := by
    have h : 8 ≤ (w+2)^3 := Nat.pow_le_pow_left (show 2 ≤ w+2 by omega) 3
    have m := Nat.mul_le_mul_right (w+2) h
    change i + 4 ≤ (w+2)^(3+1)
    rw [pow_succ]
    unfold i universeIndex
    omega
  have p : Q i ≤ (w+2)^(4*(2*i+4)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left base _
  have pos := le_Q i
  calc
    Q i + 1 ≤ Q i * 2 := by omega
    _ ≤ (w+2)^(4*(2*i+4)) * (w+2) := Nat.mul_le_mul p (by omega)
    _ = (w+2)^(4*(2*i+4)+1) := (pow_succ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold i universeIndex; omega)

noncomputable def weightedProblem : Parameterized where
  I := Poset × Matrix
  size x := x.1.code.N + csize x.2
  param x := treewidth (HasseAdj x.1.code.rel)

theorem automatic_time (M : CostModel) :
    ∃ (time : Poset × Matrix → ℕ) (C E : ℕ),
      M.Runs (fun x : Poset × Matrix => automatic x.1 x.2) time ∧
      ∀ x, time x ≤ C * ((Q (universeIndex (treewidth (HasseAdj x.1.code.rel))) + 1) *
        (x.1.code.N + csize x.2 + 1))^E := by
  let d := fun x : Poset × Matrix => x.1.code.N + csize x.2
  have self : PolyIn d d := PolyIn.self
  have n : PolyIn (fun x : Poset × Matrix => x.1.code.N) d :=
    self.mono fun _ => Nat.le_add_right _ _
  have order := PolyIn.comp (f := fun x : Poset × Matrix => x.1) polyIn_csize_posets n
  have size : PolyIn (fun x : Poset × Matrix => csize x) d := by
    refine ((order.add self).add (PolyIn.const 1)).mono fun x => ?_
    change csize x.1 + csize x.2 + 1 ≤ csize x.1 + d x + 1
    unfold d
    omega
  exact recovery_time (M := M) (P := Prod.fst) (W := Prod.snd) PTS.fst PTS.snd size

theorem fpt_automatic (M : CostModel) :
    FPTComputable M weightedProblem (fun x : Poset × Matrix => automatic x.1 x.2) := by
  obtain ⟨time,C,E,run,bound⟩ := automatic_time M
  refine ⟨time,run,fun t => C * (Q (universeIndex t) + 1)^E,E,fun x => ?_⟩
  simpa only [weightedProblem,mul_pow,Nat.mul_assoc] using bound x

/-- The unweighted solver creates the one-bit words itself. -/
def units (n : ℕ) : Matrix :=
  (List.range n).map fun _ => (List.range n).map fun _ => [true]

def minimumJumps (p : Poset) : List ℕ := automatic p (units p.code.N)

theorem scores_units (n : ℕ) : scores n (units n) = fun _ => 1 := by
  funext e
  obtain ⟨i,j⟩ := e
  change value (((units n).getD i.val []).getD j.val []) = 1
  simp [units,value]

theorem units_bumps (p : Poset) {v : List (Fin p.code.N)}
    (hv : v ∈ exts p.code.rel univ) :
    bumpWeight p.code.rel (scores p.code.N (units p.code.N)) v = bumps p.code.rel v := by
  have : IsStrictOrder _ p.code.rel := p.isPoset
  have h := pos_of_mem_exts hv
  have ok := selOf_feasible (lt := p.code.rel) (pos := posUnder v)
    h.1.1 h.1.2.1 h.1.2.2 h.2
  have tails : tailsOf (selOf p.code.rel (posUnder v)) = bumpSet p.code.rel (posUnder v) := by
    ext x
    simp [mem_tailsOf,selOf_eq_true,bumpSet]
  rw [bumpWeight,scores_units,bumps_eq_card (mem_exts.mp hv).1
    (fun x => ((mem_exts.mp hv).2.1 x).mpr (mem_univ x)),← tails,
    ← cardRel_eq_card_tailsOf _ ok.2.1]
  simp [selectionWeight,cardRel]

theorem minimumJumps_correct (p : Poset) :
    ∃ v ∈ minJumpExts (R := p.code.rel) univ, minimumJumps p = v.map Fin.val := by
  obtain ⟨v,hv,eq,best⟩ := automatic_correct p (units p.code.N)
  refine ⟨v,mem_minJumpExts.mpr ⟨hv,le_antisymm (bumps_le_maxBumps hv) ?_⟩,eq⟩
  apply maxBumps_le
  intro z hz
  rw [← units_bumps p hz,← units_bumps p hv]
  exact best z hz

theorem pts_units {M : CostModel} : PTS M units := by
  have row : PTS M fun q : ℕ × ℕ => (List.range q.1).map fun _ => [true] :=
    PTS.map₂ (F := fun _ _ => [true]) (PTS.range' PTS.fst) (PTS.const [true])
  exact PTS.map₂ (F := fun n _ => (List.range n).map fun _ => [true]) PTS.range row

noncomputable def jumpProblem : Parameterized where
  I := Poset
  size p := p.code.N
  param p := treewidth (HasseAdj p.code.rel)

theorem minimumJumps_time (M : CostModel) :
    ∃ (time : Poset → ℕ) (C E : ℕ), M.Runs minimumJumps time ∧
      ∀ p, time p ≤ C * ((Q (universeIndex (treewidth (HasseAdj p.code.rel))) + 1) *
        (p.code.N + 1))^E :=
  recovery_time (M := M) (P := fun p : Poset => p) (W := fun p => units p.code.N)
    (D := fun p => p.code.N) PTS.ident ((pts_posetCode.comp pts_N).comp pts_units)
    polyIn_csize_posets

theorem fpt_minimumJumps (M : CostModel) : FPTComputable M jumpProblem minimumJumps := by
  obtain ⟨time,C,E,run,bound⟩ := minimumJumps_time M
  refine ⟨time,run,fun t => C * (Q (universeIndex t) + 1)^E,E,fun p => ?_⟩
  simpa only [jumpProblem,mul_pow,Nat.mul_assoc] using bound p

end HasseJump.Frontier.Transfer.Traversal
