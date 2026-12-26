import MathProofs.HasseJump.RankQueries

/-! # Magnitudes of signed table entries, including numerical pruning -/
namespace HasseJump.Sheets
open Finset SignedBags URMTreewidth
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V]

theorem order_bound (A : Finset V) :
    Fintype.card (WeakOrder A) ≤ (A.card+1)^A.card := by
  let enc : WeakOrder A → (↥A → Fin (A.card + 1)) := fun a x =>
    ⟨(a.level x).val,lt_trans (a.level x).isLt (by simpa using a.numLevels.isLt)⟩
  have inj : Function.Injective enc := by
    intro a b e
    apply unique
    intro x hx y hy
    have eq (z : V) (hz : z ∈ A) : rank a z = rank b z := by
      simp only [rank,dite_eq_left hz]
      exact congrArg Fin.val (congrFun e ⟨z,hz⟩)
    rw [eq x hx,eq y hy]
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective enc inj

variable [Fintype V] (p : Rule V) (w : Weight V)

theorem coefficient (A : Finset V) (b : List V) (E : Arcs V) (r : Row) :
    |model p w A b E (point r)| ≤ ((A.card : ℤ)+1)^A.card := by
  have term (a : WeakOrder A) : |charge a * cell p w E b (rank a) (point r)| ≤ 1 := by
    unfold cell
    split
    · unfold point
      split
      · simp only [mul_one,charge,polarity,abs_mul,abs_pow,abs_neg,abs_one,one_pow,le_refl]
      · simp
    · simp
  unfold model integral
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => term a).trans ?_)
  simpa using (show (Fintype.card (WeakOrder A) : ℤ) ≤ ((A.card : ℤ)+1)^A.card by
    exact_mod_cast order_bound A)

def Single (T : Table) : Prop :=
  ∀ s a b, (s,a) ∈ T → (s,b) ∈ T → a = b

theorem single_max (U : List State) (f : State → List ℕ) :
    Single (U.flatMap fun s => bif 0 < (f s).length then [(s,maxList (f s))] else []) := by
  intro s a b ha hb
  have one (n : ℕ) (h : (s,n) ∈ U.flatMap fun t =>
      bif 0 < (f t).length then [(t,maxList (f t))] else []) : n = maxList (f s) := by
    obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp h
    simp only [Bool.cond_eq_ite] at ht
    split at ht
    · obtain ⟨e,v⟩ := Prod.mk.inj (List.mem_singleton.mp ht)
      rw [e,v]
    · exact absurd ht List.not_mem_nil
  exact (one a ha).trans (one b hb).symm

omit [Fintype V] in
theorem single_local (v : V × V → ℕ) (b : List V) (es : List (V × V)) :
    Single (Frontier.Schedule.localTable v b es) := by
  unfold Frontier.Schedule.localTable
  cases es with
  | nil =>
    intro s x y a d
    exact (mem_init_iff.mp a).2.2.2.trans (mem_init_iff.mp d).2.2.2.symm
  | cons e es =>
    rw [List.foldr_cons,arcStep_eq]
    exact single_max _ _

omit [Fintype V] in
theorem single_eval (v : V × V → ℕ) (s : Frontier.Schedule V) (E : Arcs V) :
    Single (s.eval v E) := by
  cases s with
  | tip b => exact single_local _ _ _
  | fork b ls l r =>
    rw [Frontier.Schedule.eval]
    unfold Frontier.absorb
    rw [join_eq]
    exact single_max _ _

omit [DecidableEq V] in
theorem top_point {T : Table} {b : List V} {E : Arcs V} {r : Row}
    (ok : Correct (SignedDecisions.clip w) E b T) (one : Single T) (m : r ∈ targets T) :
    Match w E b (point r) (point r) := by
  obtain ⟨⟨s,n⟩,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  intro S f hs x _
  refine ⟨rfl,fun lt => ?_⟩
  obtain ⟨a,ha,bound⟩ := ok.cover S f hs
  change (if (stateOf S b f,x) = (s,(n : ℤ)) then (1 : ℤ) else 0) = 0
  apply ite_eq_right
  intro he
  obtain ⟨es,ex⟩ := Prod.mk.inj he
  rw [es] at ha
  have e := one _ _ _ ha mem
  omega

theorem prune_row {T : Table} {M : SumTable} {r : Row} {n : ℤ}
    (h : (r,n) ∈ prune T M) : r ∈ targets T ∧ read (prune T M) (point r) = n := by
  obtain ⟨a,m,e⟩ := List.mem_map.mp h
  have ea : a = r := (Prod.mk.inj e).1
  subst r
  have en : M (point a) = n := (Prod.mk.inj e).2
  subst n
  have u := mem_targetList.mp m
  refine ⟨u,?_⟩
  rw [read_prune,sum_eq_single_of_mem _ u]
  · simp [point]
  · intro q _ ne
    rw [point,ite_eq_right (show (q.1,q.2) ≠ a from ne),mul_zero]

/-- A stored pruned row is exactly the corresponding full coefficient.
The statement applies at any sound subtree, even when its value is zero. -/
theorem optimal_entry {G : V → V → Prop} {s : Frontier.Schedule V} {D : Finset V}
    {H : Finset ℤ} {E : Arcs V} (ok : Sound p w H G s D) (sub : Frontier.Supported G D E)
    {r : Row} {n : ℤ} (h : (r,n) ∈ optimal p w s E) :
    n = model p w D s.root E (point r) ∧ |n| ≤ ((D.card : ℤ)+1)^D.card := by
  have row : r ∈ targets (s.eval (SignedDecisions.clip w) E) ∧
      read (optimal p w s E) (point r) = n := by
    cases s <;> rw [optimal] at h ⊢ <;> exact prune_row h
  have eq := ok.peak E sub _ _ (top_point w (ok.numeric E sub) (single_eval _ _ _) row.1)
  rw [row.2] at eq
  exact ⟨eq,eq.symm ▸ coefficient p w D s.root E r⟩

end
end HasseJump.Sheets
