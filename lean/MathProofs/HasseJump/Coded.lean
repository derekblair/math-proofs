import MathProofs.HasseJump.Cost
import MathProofs.HasseJump.Run

/-!
# The programme on coded inputs

The programme's tables are positional: a state speaks about the positions of a bag, never about
its elements. So relabeling the vertices of a schedule by an injective map changes no table
(`store_map`), and the universes of states matter only at the sizes of the bags (`store_congrU`).
On a schedule of a forest, every value in a table is the size of a selection realized for a
relation of arcs, so at most the number of vertices (`store_values_le`).
-/

namespace HasseJump

open HasseTreedepth Param

/-! ### Relabeling the vertices -/

section Transfer

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {φ : V → W}

/-- The schedule with its vertices relabeled. -/
def mapS (φ : V → W) (S : Schedule V) : Schedule W := S.map fun p => (φ p.1, p.2.map φ)

omit [DecidableEq V] [DecidableEq W] in
theorem getD_map_default {α β : Type*} (g : α → β) (l : List α) (i : ℕ) (d : α) :
    (l.map g).getD i (g d) = g (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

omit [DecidableEq V] [DecidableEq W] in
theorem getD_mapS (S : Schedule V) (i : ℕ) (v0 : V) :
    (mapS φ S).getD i (φ v0, []) = (φ (S.getD i (v0, [])).1, (S.getD i (v0, [])).2.map φ) :=
  getD_map_default (fun p : V × List V => (φ p.1, p.2.map φ)) S i (v0, [])

theorem eqV_map (hφ : Function.Injective φ) (v0 : V) (l l' : List V) :
    eqV (φ v0) (l.map φ) (l'.map φ) = eqV v0 l l' := by
  simp only [eqV, List.length_map, getD_map_default, hφ.eq_iff]

theorem isChild_map (hφ : Function.Injective φ) (v0 : V) (S : Schedule V) (j i : ℕ) :
    isChild (φ v0) (mapS φ S) j i = isChild v0 S j i := by
  unfold isChild
  rw [getD_mapS, getD_mapS]
  simp only [List.length_map]
  rw [show (S.getD i (v0, [])).2.map φ ++ [φ (S.getD i (v0, [])).1] =
    ((S.getD i (v0, [])).2 ++ [(S.getD i (v0, [])).1]).map φ by simp, eqV_map hφ]

omit [DecidableEq V] [DecidableEq W] in
theorem arcsFold_map {cov : V → V → Bool} {cov' : W → W → Bool}
    (hcov : ∀ x y, cov' (φ x) (φ y) = cov x y) (U : List State) (B : List V) (v : V)
    (T : Table) : arcsFold U cov' (B.map φ) (φ v) T = arcsFold U cov B v T := by
  rw [arcsFold_eq_foldl, arcsFold_eq_foldl, List.length_map]
  congr 1
  funext T k
  simp only [arcsStep, List.length_map, getD_map_default, hcov]

omit [DecidableEq V] [DecidableEq W] in
theorem nodeTab_map {cov : V → V → Bool} {cov' : W → W → Bool}
    (hcov : ∀ x y, cov' (φ x) (φ y) = cov x y) (U : ℕ → List State) (a : List V) (v : V)
    (cs : List Table) : nodeTab U cov' (a.map φ) (φ v) cs = nodeTab U cov a v cs := by
  rw [nodeTab_eq, nodeTab_eq, List.length_map,
    show a.map φ ++ [φ v] = (a ++ [v]).map φ by simp, arcsFold_map hcov]

/-- **Relabeling the vertices changes no table.** -/
theorem store_map (hφ : Function.Injective φ) {cov : V → V → Bool} {cov' : W → W → Bool}
    (hcov : ∀ x y, cov' (φ x) (φ y) = cov x y) (U : ℕ → List State) (v0 : V) (S : Schedule V) :
    store U cov' (φ v0) (mapS φ S) = store U cov v0 S := by
  unfold store
  rw [show (mapS φ S).length = S.length from List.length_map _]
  congr 1
  funext st i
  simp only [getD_mapS, isChild_map hφ, nodeTab_map hcov]

omit [DecidableEq W] in
/-- The universes of states matter only at the sizes of the bags. -/
theorem store_congrU {U U' : ℕ → List State} (cov : V → V → Bool) (v0 : V) (S : Schedule V)
    (hU : ∀ p ∈ S, U (p.2.length + 1) = U' (p.2.length + 1)) :
    store U cov v0 S = store U' cov v0 S := by
  unfold store
  refine List.foldl_ext _ _ _ fun st i hi => ?_
  have hi' : i < S.length := List.mem_range.1 hi
  have hp : S.getD i (v0, []) ∈ S := by
    rw [getD_of_lt _ hi']; exact List.getElem_mem hi'
  simp only [nodeTab_eq, hU _ hp]

end Transfer

/-! ### The values on a schedule of a forest -/

section Values

variable {V : Type*} [DecidableEq V] [Fintype V]

omit [DecidableEq V] in
theorem cardRel_le_card {S : V → V → Bool} (h : OutOk S) : cardRel S ≤ Fintype.card V := by
  unfold cardRel
  refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    fun p hp p' hp' he => ?_
  simp only [arcsOf, Finset.coe_filter, Set.mem_ofPred_eq] at hp hp'
  exact Prod.ext he (h _ _ _ hp.2 (he ▸ hp'.2))

/-- **Every value is at most the number of vertices**, on a schedule of a forest. -/
theorem store_values_le {parent : V → Option V} {S : Schedule V} (U : ℕ → List State)
    (hU : ∀ b s, s ∈ U b ↔ s ∈ allStates b) (cov : V → V → Bool)
    (hasym : ∀ x y, cov x y = true → cov y x = false) (hS : IsSched parent S) (v0 : V) :
    ∀ T ∈ store U cov v0 S, ∀ e ∈ T, e.2 ≤ Fintype.card V := by
  intro T hT e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
  have hi' : i < S.length := by rwa [store_length] at hi
  have hc := store_correct (v0 := v0) U hU cov hasym hS i hi'
  rw [getD_of_lt _ hi] at hc
  obtain ⟨Ssel, lam, hr, hle, -⟩ := hc.real e he
  exact hle.trans (cardRel_le_card hr.2.1)

end Values

/-! ### The tables of a vertex -/

/-- Every entry of the table of a vertex has a state of the universe of its bag. -/
theorem nodeTab_states {V : Type*} (U : ℕ → List State) (cov : V → V → Bool) (a : List V) (v : V)
    (cs : List Table) : ∀ e ∈ nodeTab U cov a v cs, e.1 ∈ U (a.length + 1) := by
  rw [nodeTab_eq]
  have h0 : ∀ e ∈ cs.foldl (joinStep (U (a.length + 1))) (init (U (a.length + 1))),
      e.1 ∈ U (a.length + 1) := by
    obtain ⟨-, h⟩ := joinsFold_good (U (a.length + 1)) cs (init (U (a.length + 1))) 0
      fun e he => ((good_init _).1 e he).2
    rcases h with h | h
    · intro e he
      exact ((good_init _).1 e (h ▸ he)).1
    · exact fun e he => (h.1 e he).1
  obtain ⟨-, h⟩ := arcsFold_prefix (U (a.length + 1)) cov (a ++ [v]) v
    (List.range ((a ++ [v]).length - 1))
    (cs.foldl (joinStep (U (a.length + 1))) (init (U (a.length + 1)))) _
    fun e he => value_le_csize he
  rcases h with h | h
  · intro e he
    rw [arcsFold_eq_foldl, h] at he
    exact h0 e he
  · intro e he
    rw [arcsFold_eq_foldl] at he
    exact (h.1 e he).1

/-! ### Valid inputs -/

/-- An input of the programme on vertices that are numbers: the universes of states (the entry
`b` for bags of `b` positions), the rows of the relation of arcs, and the schedule. -/
abbrev RunIn := List (List State) × List (List Bool) × Schedule ℕ

/-- A valid input: the schedule is a schedule of a forest on `Fin n`, with its vertices read as
numbers; the relation of arcs is asymmetric on `Fin n`; the universes are `allStates b` for
`b` below their number, which exceeds every bag. -/
def ValidIn (q : RunIn) : Prop :=
  ∃ (n : ℕ) (parent : Fin n → Option (Fin n)) (S' : Schedule (Fin n)),
    IsSched parent S' ∧ q.2.2 = mapS Fin.val S' ∧
    (∀ x y : Fin n, entry q.2.1 x y = true → entry q.2.1 y x = false) ∧
    (∀ p ∈ S', p.2.length + 1 < q.1.length) ∧ q.1 = (List.range q.1.length).map allStates

/-- The programme on an input. -/
def runIn (q : RunIn) : ℕ := run (fun b => q.1.getD b []) (entry q.2.1) 0 q.2.2

/-- The tables of the programme on an input. -/
def storeIn (q : RunIn) : List Table := store (fun b => q.1.getD b []) (entry q.2.1) 0 q.2.2

theorem card_le_length_of_sched {n : ℕ} {parent : Fin n → Option (Fin n)} {S : Schedule (Fin n)}
    (hS : IsSched parent S) : n ≤ S.length := by
  have h1 : (Finset.univ : Finset (Fin n)) ⊆ (S.map Prod.fst).toFinset := fun x _ =>
    List.mem_toFinset.2 (hS.total x)
  have h2 := Finset.card_le_card h1
  rw [Finset.card_univ, Fintype.card_fin] at h2
  exact h2.trans ((List.toFinset_card_le _).trans (le_of_eq (List.length_map _)))

/-- On a valid input every value of every table is at most the length of the schedule. -/
theorem storeIn_values_le {q : RunIn} (hq : ValidIn q) :
    ∀ T ∈ storeIn q, ∀ e ∈ T, e.2 ≤ q.2.2.length := by
  obtain ⟨n, parent, S', hS, hSq, hasym, hlen, hU⟩ := hq
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : S' = [] := by
      cases S' with
      | nil => rfl
      | cons p _ => exact p.1.elim0
    intro T hT
    rw [storeIn, hSq, this] at hT
    cases hT
  · have hcov : ∀ x y : Fin n, entry q.2.1 x.val y.val = (fun x y : Fin n => entry q.2.1 x y) x y :=
      fun _ _ => rfl
    have hstore : storeIn q = store allStates (fun x y : Fin n => entry q.2.1 x y) ⟨0, hn⟩ S' := by
      rw [storeIn, hSq]
      refine Eq.trans (store_map (φ := Fin.val) Fin.val_injective hcov _ ⟨0, hn⟩ S') ?_
      refine store_congrU _ _ _ fun p hp => ?_
      rw [hU, getD_of_lt _ (by rw [List.length_map, List.length_range]; exact hlen p hp),
        List.getElem_map, List.getElem_range]
    intro T hT e he
    rw [hstore] at hT
    have h := store_values_le allStates (fun _ _ => Iff.rfl) _ (fun x y => hasym x y) hS _ T hT e he
    rw [Fintype.card_fin] at h
    rw [hSq, mapS, List.length_map]
    exact h.trans (card_le_length_of_sched hS)

/-- The tables of the programme are those of `storeIn`: each is the table of a vertex. -/
theorem mem_storeIn {q : RunIn} {T : Table} (hT : T ∈ storeIn q) :
    ∃ p ∈ q.2.2, ∃ cs, T = nodeTab (fun b => q.1.getD b []) (entry q.2.1) p.2 p.1 cs := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
  have hi' : i < q.2.2.length := by rwa [storeIn, store_length] at hi
  refine ⟨q.2.2.getD i (0, []), by rw [getD_of_lt _ hi']; exact List.getElem_mem hi',
    (kids 0 q.2.2 i).map fun j => (storeIn q).getD j [], ?_⟩
  rw [← getD_of_lt [] hi, storeIn, store_nth _ _ _ _ _ hi']
  rfl

theorem csize_getD_nil {β : Type} [Code β] (l : List (List β)) (b : ℕ) :
    csize (l.getD b []) ≤ csize l + 1 :=
  (csize_getD_le l b []).trans (by rw [csize_nil])

/-- On a valid input every table has size polynomial in the size of the input. -/
theorem csize_storeIn_table {q : RunIn} (hq : ValidIn q) {T : Table} (hT : T ∈ storeIn q) :
    csize T ≤ (csize q + 1) * (2 * csize q + 4) + 1 := by
  obtain ⟨p, -, cs, rfl⟩ := mem_storeIn hT
  have hg : TabGood (q.1.getD (p.2.length + 1) []) q.2.2.length
      (nodeTab (fun b => q.1.getD b []) (entry q.2.1) p.2 p.1 cs) :=
    ⟨fun e he => ⟨nodeTab_states _ _ _ _ _ e he, storeIn_values_le hq _ hT e he⟩,
      length_nodeTab_le _ _ _ _ _⟩
  have h1 := csize_good hg
  have h2 : csize (q.1.getD (p.2.length + 1) []) ≤ csize q + 1 :=
    (csize_getD_nil _ _).trans (Nat.succ_le_succ (csize_fst_le q))
  have h3 : q.2.2.length ≤ csize q :=
    (length_le_csize _).trans ((csize_snd_le _).trans (csize_snd_le q))
  refine h1.trans (Nat.succ_le_succ (Nat.mul_le_mul h2 (by omega)))

/-- `storeStep` only appends. -/
theorem prefix_foldl_storeStep (Ul : List (List State)) (R : List (List Bool)) (S : Schedule ℕ) :
    ∀ (l : List ℕ) (st : List Table), st <+: l.foldl (storeStep Ul R S) st
  | [], st => List.prefix_refl st
  | _ :: l, st => (List.prefix_append st _).trans (prefix_foldl_storeStep Ul R S l _)

theorem mem_storeIn_of_prefix (q : RunIn) (k : ℕ) {T : Table}
    (hT : T ∈ ((List.range q.2.2.length).take k).foldl (storeStep q.1 q.2.1 q.2.2) []) :
    T ∈ storeIn q := by
  rw [storeIn, store_eq, ← List.take_append_drop k (List.range q.2.2.length), List.foldl_append]
  exact (prefix_foldl_storeStep _ _ _ _ _).subset hT

/-! ### The running time on valid inputs -/

/-- The valid inputs, coded as inputs. -/
abbrev ValidRunIn := {q : RunIn // ValidIn q}

instance : Code ValidRunIn := Code.via Subtype.val Subtype.val_injective

section Time

variable {M : CostModel}

theorem pts_val : PTS M fun x : ValidRunIn => x.1 :=
  (PTS.ident (M := M)).recode (g := fun x : ValidRunIn => x.1) fun _ => rfl

/-- The size of the tables along the fold of `store`, on a valid input. -/
theorem csize_storeIn_prefix {q : RunIn} (hq : ValidIn q) (k : ℕ) :
    csize (((List.range q.2.2.length).take k).foldl (storeStep q.1 q.2.1 q.2.2) []) ≤
      csize q * ((csize q + 1) * (2 * csize q + 4) + 1) + csize q + 1 := by
  set st := ((List.range q.2.2.length).take k).foldl (storeStep q.1 q.2.1 q.2.2) []
  have hT : ∀ T ∈ st, csize T ≤ (csize q + 1) * (2 * csize q + 4) + 1 := fun T hT =>
    csize_storeIn_table hq (mem_storeIn_of_prefix q k hT)
  have hlen : st.length ≤ csize q := by
    have h1 : st <+: storeIn q := by
      rw [storeIn, store_eq, ← List.take_append_drop k (List.range q.2.2.length), List.foldl_append]
      exact prefix_foldl_storeStep _ _ _ _ _
    have h2 := h1.length_le
    rw [storeIn, store_length] at h2
    exact h2.trans ((length_le_csize _).trans ((csize_snd_le _).trans (csize_snd_le q)))
  rw [csize_list]
  have := sum_map_le_of_mem hT
  have : st.length * ((csize q + 1) * (2 * csize q + 4) + 1) ≤
      csize q * ((csize q + 1) * (2 * csize q + 4) + 1) := Nat.mul_le_mul_right _ hlen
  omega

/-- **The tables of the programme in polynomial time**, on valid inputs, in every cost model. -/
theorem pts_storeIn : PTS M fun x : ValidRunIn => storeIn x.1 := by
  have hE : PTS M fun x : ValidRunIn => (x.1.1, x.1.2.1, x.1.2.2) :=
    pts_val.fst'.pair (pts_val.snd'.fst'.pair pts_val.snd'.snd')
  have hfold := pts_foldl_gen (pts_storeStep (M := M)) hE (PTS.const ([] : List Table))
    (PTS.range' (PTS.length' pts_val.snd'.snd'))
    (S := fun x : ValidRunIn => csize x.1 * ((csize x.1 + 1) * (2 * csize x.1 + 4) + 1) +
      csize x.1 + 1)
    (PolyIn.of_poly (g := fun s => s * ((s + 1) * (2 * s + 4) + 1) + s + 1)
      (((PolyBounded.id.mul (((PolyBounded.id.add (PolyBounded.const 1)).mul
        (((PolyBounded.const 2).mul PolyBounded.id).add (PolyBounded.const 4))).add
          (PolyBounded.const 1))).add PolyBounded.id).add (PolyBounded.const 1))
      fun _ => le_refl _)
    (fun x k _ => csize_storeIn_prefix x.2 k)
  exact hfold.of_eq fun x => store_eq _ _ _

theorem run_eq_storeIn (q : RunIn) :
    runIn q = (((List.range q.2.2.length).filter fun i =>
      decide ((q.2.2.getD i (0, [])).2.length = 0)).map
      fun i => maxList (((storeIn q).getD i []).map Prod.snd)).sum := by
  simp only [runIn, run, storeIn, beq_nat_eq_decide]

/-- **The programme in polynomial time on valid inputs**, in every cost model: the input
includes the universes of states, so the time is polynomial in the number of vertices, the
length of the schedule and the size of the universes. -/
theorem pts_runIn : PTS M fun x : ValidRunIn => runIn x.1 := by
  have hS : PTS M fun x : ValidRunIn => x.1.2.2 := pts_val.snd'.snd'
  have hst := pts_storeIn (M := M)
  have hroots : PTS M fun x : ValidRunIn => (List.range x.1.2.2.length).filter fun i =>
      decide ((x.1.2.2.getD i (0, [])).2.length = 0) :=
    PTS.filter₂ (PTS.range' (PTS.length' hS))
      (PTS.eq' (PTS.length' (PTS.getD' (pts_up hS) PTS.snd (0, [])).snd') (PTS.const 0))
  have hmax : PTS M fun q : ValidRunIn × ℕ => maxList (((storeIn q.1.1).getD q.2 []).map Prod.snd) :=
    pts_maxList (PTS.map₂ (F := fun _ e => e.2) (PTS.getD' (pts_up hst) PTS.snd [])
      PTS.snd.snd')
  exact (PTS.sum' (PTS.map₂ hroots hmax)).of_eq fun x => run_eq_storeIn x.1

end Time

end HasseJump
