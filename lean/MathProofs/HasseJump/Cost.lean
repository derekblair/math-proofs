import MathProofs.HasseJump.Bound
import MathProofs.HasseJump.Codes

/-!
# The operations of the programme in polynomial time

A state is coded as the triple of its code and its two bit lists (`State.toData`). In every
cost model, each operation of the programme on tables runs in time polynomial in the size of
the code of its arguments and returns a result of polynomial size (`PTS`): the comparisons of
lists and states (`pts_eqN`, `pts_eqB`, `pts_stateEq`), the count of a code (`pts_cnt`), the
restriction of a state and of a table (`pts_forget`, `pts_forgetTab`), compatibility and merging
of states (`pts_compat`, `pts_merge`), the maximum of a list (`pts_maxList`), and the three steps
`init`, `join` and `arcStep` with a universe of states given as an argument (`pts_init`,
`pts_join`, `pts_arcStep`).
-/

namespace HasseJump

open HasseTreedepth Param

/-! ### The code of a state -/

/-- The data of a state: its code and its two bit lists. -/
def State.toData (s : State) : List ℕ × List Bool × List Bool := (s.g, s.ib, s.ob)

theorem State.toData_injective : Function.Injective State.toData := by
  rintro ⟨g, i, o⟩ ⟨g', i', o'⟩ h
  simp only [State.toData, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

instance : Code State := Code.via State.toData State.toData_injective

theorem csize_state (s : State) : csize s = csize s.g + csize s.ib + csize s.ob + 2 := by
  show csize (s.g, s.ib, s.ob) = _
  simp only [csize_prod]
  omega

section Ops

variable {M : CostModel} {α : Type} [Code α]

theorem pts_g {f : α → State} (hf : PTS M f) : PTS M fun a => (f a).g :=
  ((hf.recode (g := fun a => (f a).toData) fun _ => rfl).comp PTS.fst).of_eq fun _ => rfl

theorem pts_ib {f : α → State} (hf : PTS M f) : PTS M fun a => (f a).ib :=
  ((hf.recode (g := fun a => (f a).toData) fun _ => rfl).comp (PTS.snd.comp PTS.fst)).of_eq
    fun _ => rfl

theorem pts_ob {f : α → State} (hf : PTS M f) : PTS M fun a => (f a).ob :=
  ((hf.recode (g := fun a => (f a).toData) fun _ => rfl).comp (PTS.snd.comp PTS.snd)).of_eq
    fun _ => rfl

theorem pts_mk {G : α → List ℕ} {I O : α → List Bool} (hG : PTS M G) (hI : PTS M I)
    (hO : PTS M O) : PTS M fun a => (⟨G a, I a, O a⟩ : State) :=
  (hG.pair (hI.pair hO)).recode fun _ => rfl

/-- Conjunction over a computed list with a computed predicate. -/
theorem pts_allB {β : Type} [Code β] {L : α → List β} {F : α × β → Bool}
    (hL : PTS M L) (hF : PTS M fun q : α × β => F q) :
    PTS M fun a => (L a).all fun z => F (a, z) := by
  have h1 : PTS M fun q : α × List β => q.2.map fun z => F (q.1, z) := PTS.map (f := F) hF
  have h2 : PTS M fun a => (L a).map fun z => F (a, z) := (PTS.ident.pair hL).comp h1
  have h3 : PTS M fun a => ((L a).map fun z => F (a, z)).all id := h2.comp PTS.all
  refine h3.of_eq fun a => ?_
  rw [List.all_map]
  rfl

/-- Lift a function of the first component to pairs. -/
theorem pts_up {β γ : Type} [Code β] [Code γ] {f : α → γ} (hf : PTS M f) :
    PTS M fun q : α × β => f q.1 :=
  PTS.fst.comp hf

theorem pts_eqN {L L' : α → List ℕ} (hL : PTS M L) (hL' : PTS M L') :
    PTS M fun a => eqN (L a) (L' a) := by
  have hF : PTS M fun q : α × ℕ => decide ((L q.1).getD q.2 0 = (L' q.1).getD q.2 0) :=
    PTS.eq' (PTS.getD' (pts_up hL) PTS.snd 0) (PTS.getD' (pts_up hL') PTS.snd 0)
  exact ((PTS.eq' (PTS.length' hL) (PTS.length' hL')).and'
    (pts_allB (PTS.range' (PTS.length' hL)) hF)).of_eq fun _ => rfl

theorem pts_eqB {L L' : α → List Bool} (hL : PTS M L) (hL' : PTS M L') :
    PTS M fun a => eqB (L a) (L' a) := by
  have hb : ∀ (f : α × ℕ → Bool), PTS M f → PTS M fun q => (f q).toNat := fun f hf =>
    (PTS.cond' hf (PTS.const 1) (PTS.const 0)).of_eq fun q => by cases f q <;> rfl
  have hF : PTS M fun q : α × ℕ => decide ((L q.1).getD q.2 false = (L' q.1).getD q.2 false) :=
    (PTS.eq' (hb _ (PTS.getD' (pts_up hL) PTS.snd false)) (hb _ (PTS.getD' (pts_up hL') PTS.snd false))).of_eq
      fun q => by
        cases (L q.1).getD q.2 false <;> cases (L' q.1).getD q.2 false <;> decide
  exact ((PTS.eq' (PTS.length' hL) (PTS.length' hL')).and'
    (pts_allB (PTS.range' (PTS.length' hL)) hF)).of_eq fun _ => rfl

theorem pts_stateEq {f f' : α → State} (hf : PTS M f) (hf' : PTS M f') :
    PTS M fun a => stateEq (f a) (f' a) :=
  (((pts_eqN (pts_g hf) (pts_g hf')).and' (pts_eqB (pts_ib hf) (pts_ib hf'))).and'
    (pts_eqB (pts_ob hf) (pts_ob hf'))).of_eq fun _ => rfl

theorem pts_cnt {G : α → List ℕ} {B P : α → ℕ} (hG : PTS M G) (hB : PTS M B) (hP : PTS M P) :
    PTS M fun a => cnt (G a) (B a) (P a) :=
  (PTS.length' (PTS.filter₂ (PTS.range' hB)
    (PTS.le' (PTS.getD' (pts_up hG) PTS.snd 0) (PTS.getD' (pts_up hG) (pts_up hP) 0)))).of_eq fun _ => rfl

theorem pts_takeB {N : α → ℕ} {L : α → List Bool} (hN : PTS M N) (hL : PTS M L) :
    PTS M fun a => takeB (N a) (L a) :=
  (PTS.map₂ (PTS.range' hN) (PTS.getD' (pts_up hL) PTS.snd false)).of_eq fun _ => rfl

theorem pts_forget {f : α → State} (hf : PTS M f) : PTS M fun a => forget (f a) := by
  have hb : PTS M fun a => (f a).g.length - 1 := (PTS.length' (pts_g hf)).sub (PTS.const 1)
  exact (pts_mk (PTS.map₂ (PTS.range' hb) (pts_cnt (pts_up (pts_g hf)) (pts_up hb) PTS.snd))
    (pts_takeB hb (pts_ib hf)) (pts_takeB hb (pts_ob hf))).of_eq fun _ => rfl

theorem pts_forgetTab {T : α → Table} (hT : PTS M T) : PTS M fun a => forgetTab (T a) :=
  (PTS.map₂ hT ((pts_forget (PTS.snd.fst')).pair PTS.snd.snd')).of_eq fun _ => rfl

theorem pts_clearBit {L : α → List Bool} {K : α → ℕ} (hL : PTS M L) (hK : PTS M K) :
    PTS M fun a => clearBit (L a) (K a) := by
  have hF : PTS M fun q : α × ℕ => if q.2 = K q.1 then false else (L q.1).getD q.2 false :=
    PTS.ite (PTS.eq' PTS.snd (pts_up hK)).1 (PTS.const false) (PTS.getD' (pts_up hL) PTS.snd false)
  exact (PTS.map₂ (PTS.range' (PTS.length' hL)) hF).of_eq fun _ => rfl

theorem pts_zipOr {L L' : α → List Bool} (hL : PTS M L) (hL' : PTS M L') :
    PTS M fun a => zipOr (L a) (L' a) :=
  (PTS.map₂ (PTS.range' (PTS.length' hL))
    ((PTS.getD' (pts_up hL) PTS.snd false).or' (PTS.getD' (pts_up hL') PTS.snd false))).of_eq fun _ => rfl

theorem pts_compat {f f' : α → State} (hf : PTS M f) (hf' : PTS M f') :
    PTS M fun a => compat (f a) (f' a) := by
  have hF : PTS M fun q : α × ℕ =>
      !((f q.1).ib.getD q.2 false && (f' q.1).ib.getD q.2 false) &&
        !((f q.1).ob.getD q.2 false && (f' q.1).ob.getD q.2 false) :=
    (((PTS.getD' (pts_up (pts_ib hf)) PTS.snd false).and'
        (PTS.getD' (pts_up (pts_ib hf')) PTS.snd false)).not').and'
      (((PTS.getD' (pts_up (pts_ob hf)) PTS.snd false).and'
        (PTS.getD' (pts_up (pts_ob hf')) PTS.snd false)).not')
  exact ((pts_eqN (pts_g hf) (pts_g hf')).and'
    (pts_allB (PTS.range' (PTS.length' (pts_ib hf))) hF)).of_eq fun _ => rfl

theorem pts_merge {f f' : α → State} (hf : PTS M f) (hf' : PTS M f') :
    PTS M fun a => merge (f a) (f' a) :=
  (pts_mk (pts_g hf) (pts_zipOr (pts_ib hf) (pts_ib hf'))
    (pts_zipOr (pts_ob hf) (pts_ob hf'))).of_eq fun _ => rfl

/-! ### The maximum of a list -/

theorem maxList_lt_csize (l : List ℕ) : maxList l + 1 ≤ csize l := by
  by_cases h : l = []
  · subst h; rfl
  · exact csize_le_of_mem (maxList_mem h)

theorem csize_unit (u : Unit) : csize u = 1 := rfl

theorem pt_maxList : PT M maxList := by
  have hstep : PTS M fun q : Unit × ℕ × ℕ => max q.2.1 q.2.2 := by
    have h : PTS M fun q : Unit × ℕ × ℕ =>
        bif decide (q.2.1 ≤ q.2.2) then q.2.2 else q.2.1 :=
      PTS.cond' (PTS.of_bool (PTS.le' PTS.snd.fst' PTS.snd.snd').1) PTS.snd.snd' PTS.snd.fst'
    refine h.of_eq fun q => ?_
    by_cases hq : q.2.1 ≤ q.2.2
    · simp [hq]
    · simp [hq, Nat.max_eq_left (Nat.le_of_not_le hq)]
  obtain ⟨t, ht, C, e, hC⟩ := hstep.1
  have hfold : PT M fun q : Unit × List ℕ => q.2.foldl (fun acc a => max acc a) 0 :=
    PT.foldl (P := fun q acc => acc ≤ csize q) (B := fun q => C * (3 * csize q + 2) ^ e) 0 ht
      (fun q => ⟨Nat.zero_le _, fun a ha acc hacc => Nat.max_le.2 ⟨hacc,
        le_trans (Nat.le_succ a) (le_trans (csize_le_of_mem ha) (csize_snd_le q))⟩⟩)
      (fun q a ha acc hacc => by
        refine le_trans (hC _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
        have h1 : a + 1 ≤ csize q.2 := csize_le_of_mem ha
        obtain ⟨u, l⟩ := q
        simp only [csize_prod, csize_nat, csize_unit] at *
        omega)
      (PolyIn.of_poly (g := fun s => C * (3 * s + 2) ^ e)
        ((PolyBounded.const C).mul ((((PolyBounded.const 3).mul PolyBounded.id).add
          (PolyBounded.const 2)).pow e)) fun _ => le_refl _)
  have hp : PTS M fun l : List ℕ => ((), l) := (PTS.const ()).pair PTS.ident
  exact (PT.comp hp.1 hfold hp.2).of_eq fun _ => rfl

theorem pts_maxList {L : α → List ℕ} (hL : PTS M L) : PTS M fun a => maxList (L a) :=
  hL.comp ⟨pt_maxList, PolyIn.self.mono fun l => by
    simp only [csize_nat]
    exact maxList_lt_csize l⟩

/-! ### The steps -/

theorem pts_init {U : α → List State} (hU : PTS M U) : PTS M fun a => init (U a) := by
  have hall : ∀ {β : Type} [Code β] {L : β → List Bool}, PTS M L → PTS M fun b => (L b).all not :=
    fun hL => (pts_allB hL (PTS.not' PTS.snd)).of_eq fun _ => rfl
  exact (PTS.map₂ (PTS.filter₂ hU ((hall (pts_ib PTS.snd)).and' (hall (pts_ob PTS.snd))))
    (PTS.snd.pair (PTS.const 0))).of_eq fun _ => rfl

/-- The values of the compatible pairs of entries of two tables whose merge is `s`. -/
def joinVals (T T' : Table) (s : State) : List ℕ :=
  T.flatMap fun e =>
    (T'.filter fun e' => compat e.1 e'.1 && stateEq (merge e.1 e'.1) s).map fun e' => e.2 + e'.2

theorem pts_joinVals {T T' : α → Table} {f : α → State} (hT : PTS M T) (hT' : PTS M T')
    (hf : PTS M f) : PTS M fun a => joinVals (T a) (T' a) (f a) := by
  have hP : PTS M fun q : (α × (State × ℕ)) × (State × ℕ) =>
      compat q.1.2.1 q.2.1 && stateEq (merge q.1.2.1 q.2.1) (f q.1.1) :=
    (pts_compat PTS.fst.snd'.fst' PTS.snd.fst').and'
      (pts_stateEq (pts_merge PTS.fst.snd'.fst' PTS.snd.fst') (pts_up (pts_up hf)))
  have hF : PTS M fun q : α × (State × ℕ) =>
      ((T' q.1).filter fun e' => compat q.2.1 e'.1 && stateEq (merge q.2.1 e'.1) (f q.1)).map
        fun e' => q.2.2 + e'.2 :=
    PTS.map₂ (PTS.filter₂ (pts_up hT') hP) (PTS.fst.snd'.snd'.add PTS.snd.snd')
  exact (PTS.flatMap₂ hT hF).of_eq fun _ => rfl

/-- The entry of a step for the state `s`, from the list of candidate values. -/
def bestEntry (s : State) (l : List ℕ) : List (State × ℕ) :=
  bif decide (0 < l.length) then [(s, maxList l)] else []

theorem pts_bestEntry {f : α → State} {L : α → List ℕ} (hf : PTS M f) (hL : PTS M L) :
    PTS M fun a => bestEntry (f a) (L a) :=
  PTS.cond' (PTS.of_bool (PTS.lt' (PTS.const 0) (PTS.length' hL)).1)
    (PTS.cons' (hf.pair (pts_maxList hL)) (PTS.const [])) (PTS.const [])

theorem join_eq (U : List State) (T T' : Table) :
    join U T T' = U.flatMap fun s => bestEntry s (joinVals T T' s) := rfl

theorem pts_join {U : α → List State} {T T' : α → Table} (hU : PTS M U) (hT : PTS M T)
    (hT' : PTS M T') : PTS M fun a => join (U a) (T a) (T' a) :=
  (PTS.flatMap₂ hU (pts_bestEntry PTS.snd
    (pts_joinVals (pts_up hT) (pts_up hT') PTS.snd))).of_eq fun _ => join_eq _ _ _

/-- The candidate values of `arcStep` for the state `s`. -/
def arcVals (pa pb : ℕ) (T : Table) (s : State) : List ℕ :=
  (T.filter fun e => stateEq e.1 s && decide (s.g.getD pa 0 < s.g.getD pb 0)).map Prod.snd ++
  (T.filter fun e => stateEq e.1 ⟨s.g, clearBit s.ib pb, clearBit s.ob pa⟩ &&
      s.ib.getD pb false && s.ob.getD pa false &&
      decide (e.1.g.getD pa 0 = e.1.g.getD pb 0)).map fun e => e.2 + 1

theorem beq_nat_eq_decide (x y : ℕ) : (x == y) = decide (x = y) := by
  cases h : decide (x = y) <;> simp_all

theorem arcStep_eq (U : List State) (pa pb : ℕ) (T : Table) :
    arcStep U pa pb T = U.flatMap fun s => bestEntry s (arcVals pa pb T s) := by
  simp only [arcStep, arcVals, bestEntry, beq_nat_eq_decide]
  rfl

theorem pts_arcVals {PA PB : α → ℕ} {T : α → Table} {f : α → State} (hPA : PTS M PA)
    (hPB : PTS M PB) (hT : PTS M T) (hf : PTS M f) :
    PTS M fun a => arcVals (PA a) (PB a) (T a) (f a) := by
  have hsg : PTS M fun q : α × (State × ℕ) => (f q.1).g := pts_g (pts_up hf)
  have h1 : PTS M fun q : α × (State × ℕ) =>
      stateEq q.2.1 (f q.1) && decide ((f q.1).g.getD (PA q.1) 0 < (f q.1).g.getD (PB q.1) 0) :=
    (pts_stateEq PTS.snd.fst' (pts_up hf)).and'
      (PTS.of_bool (PTS.lt' (PTS.getD' hsg (pts_up hPA) 0) (PTS.getD' hsg (pts_up hPB) 0)).1)
  have hs' : PTS M fun q : α × (State × ℕ) =>
      (⟨(f q.1).g, clearBit (f q.1).ib (PB q.1), clearBit (f q.1).ob (PA q.1)⟩ : State) :=
    pts_mk hsg (pts_clearBit (pts_ib (pts_up hf)) (pts_up hPB))
      (pts_clearBit (pts_ob (pts_up hf)) (pts_up hPA))
  have heg : PTS M fun q : α × (State × ℕ) => q.2.1.g := pts_g PTS.snd.fst'
  have h2 : PTS M fun q : α × (State × ℕ) =>
      stateEq q.2.1 ⟨(f q.1).g, clearBit (f q.1).ib (PB q.1), clearBit (f q.1).ob (PA q.1)⟩ &&
        (f q.1).ib.getD (PB q.1) false && (f q.1).ob.getD (PA q.1) false &&
        decide (q.2.1.g.getD (PA q.1) 0 = q.2.1.g.getD (PB q.1) 0) :=
    (((pts_stateEq PTS.snd.fst' hs').and' (PTS.getD' (pts_ib (pts_up hf)) (pts_up hPB) false)).and'
      (PTS.getD' (pts_ob (pts_up hf)) (pts_up hPA) false)).and'
      (PTS.eq' (PTS.getD' heg (pts_up hPA) 0) (PTS.getD' heg (pts_up hPB) 0))
  exact (PTS.append' (PTS.map₂ (PTS.filter₂ hT h1) PTS.snd.snd')
    (PTS.map₂ (PTS.filter₂ hT h2) (PTS.snd.snd'.add (PTS.const 1)))).of_eq fun _ => rfl

theorem pts_arcStep {U : α → List State} {PA PB : α → ℕ} {T : α → Table} (hU : PTS M U)
    (hPA : PTS M PA) (hPB : PTS M PB) (hT : PTS M T) :
    PTS M fun a => arcStep (U a) (PA a) (PB a) (T a) :=
  (PTS.flatMap₂ hU (pts_bestEntry PTS.snd
    (pts_arcVals (pts_up hPA) (pts_up hPB) (pts_up hT) PTS.snd))).of_eq fun _ => arcStep_eq _ _ _ _

/-! ### Folds, bounded along the actual accumulators -/

theorem mem_foldAccs {β γ : Type} {f : β → γ → β} :
    ∀ {acc : β} {l : List γ} {p : β × γ}, p ∈ foldAccs f acc l →
      ∃ k, k < l.length ∧ p.1 = (l.take k).foldl f acc ∧ p.2 ∈ l
  | _, [], _, h => by cases h
  | acc, a :: l, p, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨0, by simp, rfl, List.mem_cons_self⟩
    · obtain ⟨k, hk, h1, h2⟩ := mem_foldAccs h
      exact ⟨k + 1, by simpa using hk, by simpa using h1, List.mem_cons_of_mem _ h2⟩

/-- **A fold in polynomial time**, when the actual accumulators of the fold and its result have
sizes bounded by a polynomial `S` of the input, and the step is `PTS`. The bound is required
only along the fold that is computed, not for every accumulator. -/
theorem pts_foldl_acc {β γ δ : Type} [Code β] [Code γ] [Code δ] {f : γ × β × δ → β}
    (hf : PTS M f) {S : γ × β × List δ → ℕ} (hS : PolyIn S csize)
    (hacc : ∀ q : γ × β × List δ, ∀ k ≤ q.2.2.length,
      csize ((q.2.2.take k).foldl (fun acc a => f (q.1, acc, a)) q.2.1) ≤ S q) :
    PTS M fun q : γ × β × List δ => q.2.2.foldl (fun acc a => f (q.1, acc, a)) q.2.1 := by
  obtain ⟨t, ht, C, e, hC⟩ := hf.1
  have hrun := M.foldl ht
  set B : γ × β × List δ → ℕ := fun q => C * (2 * csize q + S q + 3) ^ e
  have hb : ∀ q : γ × β × List δ, ∀ p ∈ foldAccs (fun acc a => f (q.1, acc, a)) q.2.1 q.2.2,
      t (q.1, p.1, p.2) ≤ B q := by
    intro q p hp
    obtain ⟨k, hk, h1, h2⟩ := mem_foldAccs hp
    refine (hC _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    have ha := hacc q k (le_of_lt hk)
    rw [← h1] at ha
    have hc2 : csize p.2 ≤ csize q.2.2 := csize_le_of_mem h2
    have hq1 := csize_fst_le q
    have hq2 := csize_snd_le q
    have hq22 := csize_snd_le q.2
    simp only [csize_prod]
    omega
  have hB : PolyIn B csize := by
        obtain ⟨D, d, hD⟩ := hS
        refine ⟨C * (D + 5) ^ e, d * e + e, fun q => ?_⟩
        have h1 : 2 * csize q + S q + 3 ≤ (D + 5) * (csize q + 1) ^ (d + 1) := by
          have hp := one_le_succ_pow (csize q) d
          have hq := hD q
          have : (csize q + 1) ^ (d + 1) = (csize q + 1) ^ d * (csize q + 1) := pow_succ _ _
          nlinarith
        calc B q = C * (2 * csize q + S q + 3) ^ e := rfl
          _ ≤ C * ((D + 5) * (csize q + 1) ^ (d + 1)) ^ e :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 e)
          _ = C * (D + 5) ^ e * (csize q + 1) ^ (d * e + e) := by
              rw [mul_pow, ← pow_mul]; ring
  refine ⟨⟨_, M.mono hrun (t' := fun q => q.2.2.length * B q + q.2.2.length + 1) fun q => ?_,
    ((PolyIn.self.mono fun q => (length_le_csize _).trans ((csize_snd_le _).trans
      (csize_snd_le q))).mul hB |>.add (PolyIn.self.mono fun q => (length_le_csize _).trans
        ((csize_snd_le _).trans (csize_snd_le q)))).add (PolyIn.const 1)⟩, ?_⟩
  · have hsum : ((foldAccs (fun acc a => f (q.1, acc, a)) q.2.1 q.2.2).map
        fun p => t (q.1, p.1, p.2)).sum ≤
        ((foldAccs (fun acc a => f (q.1, acc, a)) q.2.1 q.2.2).map fun _ => B q).sum :=
      List.sum_le_sum fun p hp => hb q p hp
    rw [sum_map_const', foldAccs_length] at hsum
    omega
  · refine hS.mono fun q => ?_
    have := hacc q q.2.2.length (le_refl _)
    rwa [List.take_length] at this

/-! ### Entries of the steps -/

/-- Every entry of `T` has a state of `U` and a value at most `m`, and `T` has at most one entry
per state of `U`. -/
def Good (U : List State) (m : ℕ) (T : Table) : Prop :=
  (∀ e ∈ T, e.1 ∈ U ∧ e.2 ≤ m) ∧ T.length ≤ U.length

theorem csize_good {U : List State} {m : ℕ} {T : Table} (h : Good U m T) :
    csize T ≤ csize U * (csize U + m + 3) + 1 := by
  have he : ∀ e ∈ T, csize e ≤ csize U + m + 2 := by
    intro e he
    obtain ⟨h1, h2⟩ := h.1 e he
    have := csize_le_of_mem h1
    rw [show csize e = csize e.1 + csize e.2 + 1 from rfl, csize_nat]
    omega
  have hsum := sum_map_le_of_mem he
  have hlen : T.length ≤ csize U := h.2.trans (length_le_csize U)
  rw [csize_list]
  have : T.length * (csize U + m + 2) ≤ csize U * (csize U + m + 2) := Nat.mul_le_mul_right _ hlen
  nlinarith

theorem good_mono {U : List State} {m m' : ℕ} {T : Table} (h : Good U m T) (hm : m ≤ m') :
    Good U m' T :=
  ⟨fun e he => ⟨(h.1 e he).1, (h.1 e he).2.trans hm⟩, h.2⟩

theorem mem_bestEntry {s : State} {l : List ℕ} {e : State × ℕ} (h : e ∈ bestEntry s l) :
    e.1 = s ∧ e.2 = maxList l := by
  unfold bestEntry at h
  cases hc : decide (0 < l.length)
  · rw [hc] at h; cases h
  · rw [hc] at h
    rcases List.mem_singleton.1 h with rfl
    exact ⟨rfl, rfl⟩

theorem value_le_csize {T : Table} {e : State × ℕ} (h : e ∈ T) : e.2 ≤ csize T := by
  have := csize_le_of_mem h
  rw [show csize e = csize e.1 + csize e.2 + 1 from rfl, csize_nat] at this
  omega

theorem good_init (U : List State) : Good U 0 (init U) := by
  refine ⟨fun e he => ?_, length_init_le U⟩
  rw [init, List.mem_map] at he
  obtain ⟨s, hs, rfl⟩ := he
  exact ⟨(List.mem_filter.1 hs).1, le_refl _⟩

theorem good_arcStep {U : List State} {pa pb m : ℕ} {T : Table} (hT : ∀ e ∈ T, e.2 ≤ m) :
    Good U (m + 1) (arcStep U pa pb T) := by
  refine ⟨fun e he => ?_, length_arcStep_le U pa pb T⟩
  rw [arcStep_eq, List.mem_flatMap] at he
  obtain ⟨s, hs, he⟩ := he
  obtain ⟨h1, h2⟩ := mem_bestEntry he
  refine ⟨h1 ▸ hs, h2 ▸ maxList_le fun x hx => ?_⟩
  rw [arcVals, List.mem_append, List.mem_map, List.mem_map] at hx
  rcases hx with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
  · exact (hT e' (List.mem_filter.1 he').1).trans (Nat.le_succ m)
  · exact Nat.succ_le_succ (hT e' (List.mem_filter.1 he').1)

theorem good_join {U : List State} {m m' : ℕ} {T T' : Table} (hT : ∀ e ∈ T, e.2 ≤ m)
    (hT' : ∀ e ∈ T', e.2 ≤ m') : Good U (m + m') (join U T T') := by
  refine ⟨fun e he => ?_, length_join_le U T T'⟩
  rw [join_eq, List.mem_flatMap] at he
  obtain ⟨s, hs, he⟩ := he
  obtain ⟨h1, h2⟩ := mem_bestEntry he
  refine ⟨h1 ▸ hs, h2 ▸ maxList_le fun x hx => ?_⟩
  rw [joinVals, List.mem_flatMap] at hx
  obtain ⟨a, ha, hx⟩ := hx
  rw [List.mem_map] at hx
  obtain ⟨b, hb, rfl⟩ := hx
  exact Nat.add_le_add (hT a ha) (hT' b (List.mem_filter.1 hb).1)

/-! ### The arcs of a vertex -/

/-- One step of `arcsFold`. -/
def arcsStep {V : Type*} (U : List State) (cov : V → V → Bool) (B : List V) (v : V) (T : Table)
    (k : ℕ) : Table :=
  bif cov v (B.getD k v) then arcStep U (B.length - 1) k T
  else bif cov (B.getD k v) v then arcStep U k (B.length - 1) T else T

theorem arcsFold_eq {V : Type*} (U : List State) (cov : V → V → Bool) (B : List V) (v : V)
    (T : Table) :
    arcsFold U cov B v T = (List.range (B.length - 1)).foldl (arcsStep U cov B v) T := rfl

theorem arcsStep_cases {V : Type*} (U : List State) (cov : V → V → Bool) (B : List V) (v : V)
    (T : Table) (k : ℕ) :
    arcsStep U cov B v T k = T ∨ ∃ pa pb, arcsStep U cov B v T k = arcStep U pa pb T := by
  unfold arcsStep
  cases cov v (B.getD k v)
  · cases cov (B.getD k v) v
    · exact Or.inl rfl
    · exact Or.inr ⟨_, _, rfl⟩
  · exact Or.inr ⟨_, _, rfl⟩

/-- Along `arcsFold`, the table is the initial one or has states of `U`, and the values grow by at
most one per step. -/
theorem arcsFold_prefix {V : Type*} (U : List State) (cov : V → V → Bool) (B : List V) (v : V) :
    ∀ (l : List ℕ) (T : Table) (m : ℕ), (∀ e ∈ T, e.2 ≤ m) →
      (∀ e ∈ l.foldl (arcsStep U cov B v) T, e.2 ≤ m + l.length) ∧
      (l.foldl (arcsStep U cov B v) T = T ∨ Good U (m + l.length) (l.foldl (arcsStep U cov B v) T))
  | [], T, m, hT => ⟨hT, Or.inl rfl⟩
  | k :: l, T, m, hT => by
    have hstep : (∀ e ∈ arcsStep U cov B v T k, e.2 ≤ m + 1) ∧
        (arcsStep U cov B v T k = T ∨ Good U (m + 1) (arcsStep U cov B v T k)) := by
      rcases arcsStep_cases U cov B v T k with h | ⟨pa, pb, h⟩
      · rw [h]; exact ⟨fun e he => (hT e he).trans (Nat.le_succ m), Or.inl rfl⟩
      · rw [h]
        have := good_arcStep (U := U) (pa := pa) (pb := pb) hT
        exact ⟨fun e he => (this.1 e he).2, Or.inr this⟩
    obtain ⟨ih1, ih2⟩ := arcsFold_prefix U cov B v l _ (m + 1) hstep.1
    rw [List.foldl_cons, List.length_cons]
    refine ⟨fun e he => (ih1 e he).trans (by omega), ?_⟩
    rcases ih2 with h | h
    · rw [h]
      rcases hstep.2 with h' | h'
      · exact Or.inl h'
      · exact Or.inr (good_mono h' (by omega))
    · exact Or.inr (good_mono h (by omega))

theorem csize_arcsFold_prefix {V : Type*} (U : List State) (cov : V → V → Bool) (B : List V)
    (v : V) (l : List ℕ) (T : Table) :
    csize (l.foldl (arcsStep U cov B v) T) ≤
      csize T + csize U * (csize U + csize T + l.length + 3) + 1 := by
  obtain ⟨-, h⟩ := arcsFold_prefix U cov B v l T (csize T) fun e he => value_le_csize he
  rcases h with h | h
  · rw [h]; omega
  · refine (csize_good h).trans ?_
    rw [show csize U + (csize T + l.length) + 3 = csize U + csize T + l.length + 3 by omega]
    omega

theorem getD_eq_cond {β : Type*} (l : List β) (k : ℕ) (d d' : β) :
    l.getD k d = bif decide (k < l.length) then l.getD k d' else d := by
  by_cases h : k < l.length
  · simp [h]
  · simp [h]

theorem pts_getD_var {β : Type} [Code β] {L : α → List β} {K : α → ℕ} {D : α → β} (d' : β)
    (hL : PTS M L) (hK : PTS M K) (hD : PTS M D) : PTS M fun a => (L a).getD (K a) (D a) :=
  (PTS.cond' (PTS.of_bool (PTS.lt' hK (PTS.length' hL)).1) (PTS.getD' hL hK d') hD).of_eq
    fun _ => getD_eq_cond _ _ _ _

/-- `arcsFold` on vertices that are numbers, with the arcs read from rows of Booleans, in
polynomial time. -/
theorem pts_arcsFold {U : α → List State} {R : α → List (List Bool)} {B : α → List ℕ}
    {v : α → ℕ} {T : α → Table} (hU : PTS M U) (hR : PTS M R) (hB : PTS M B) (hv : PTS M v)
    (hT : PTS M T) :
    PTS M fun a => arcsFold (U a) (entry (R a)) (B a) (v a) (T a) := by
  have hstep : PTS M fun q : (List State × List (List Bool) × List ℕ × ℕ) × Table × ℕ =>
      arcsStep q.1.1 (entry q.1.2.1) q.1.2.2.1 q.1.2.2.2 q.2.1 q.2.2 := by
    have hU' : PTS M fun q : (List State × List (List Bool) × List ℕ × ℕ) × Table × ℕ => q.1.1 :=
      PTS.fst.fst'
    have hR' : PTS M fun q : (List State × List (List Bool) × List ℕ × ℕ) × Table × ℕ =>
      q.1.2.1 := PTS.fst.snd'.fst'
    have hB' : PTS M fun q : (List State × List (List Bool) × List ℕ × ℕ) × Table × ℕ =>
      q.1.2.2.1 := PTS.fst.snd'.snd'.fst'
    have hv' : PTS M fun q : (List State × List (List Bool) × List ℕ × ℕ) × Table × ℕ =>
      q.1.2.2.2 := PTS.fst.snd'.snd'.snd'
    have hT' : PTS M fun q : (List State × List (List Bool) × List ℕ × ℕ) × Table × ℕ =>
      q.2.1 := PTS.snd.fst'
    have hk : PTS M fun q : (List State × List (List Bool) × List ℕ × ℕ) × Table × ℕ =>
      q.2.2 := PTS.snd.snd'
    have hBk := pts_getD_var 0 hB' hk hv'
    have hl : PTS M fun q : (List State × List (List Bool) × List ℕ × ℕ) × Table × ℕ =>
          q.1.2.2.1.length - 1 := (PTS.length' hB').sub (PTS.const 1)
    exact PTS.cond' (pts_entry hR' hv' hBk) (pts_arcStep hU' hl hk hT')
      (PTS.cond' (pts_entry hR' hBk hv') (pts_arcStep hU' hk hl hT') hT')
  have hfold := pts_foldl_acc hstep (S := fun q => csize q + csize q * (3 * csize q + 3) + 1)
    (PolyIn.of_poly (g := fun s => s + s * (3 * s + 3) + 1)
      ((PolyBounded.id.add (PolyBounded.id.mul (((PolyBounded.const 3).mul PolyBounded.id).add
        (PolyBounded.const 3)))).add (PolyBounded.const 1)) fun _ => le_refl _)
    (fun q k hk => by
      have h := csize_arcsFold_prefix q.1.1 (entry q.1.2.1) q.1.2.2.1 q.1.2.2.2 (q.2.2.take k) q.2.1
      have h1 : csize q.1.1 ≤ csize q := (csize_fst_le _).trans (csize_fst_le q)
      have h2 : csize q.2.1 ≤ csize q := (csize_fst_le _).trans (csize_snd_le q)
      have h3 : (q.2.2.take k).length ≤ csize q :=
        (by rw [List.length_take]; exact min_le_right _ _ |>.trans ((length_le_csize _).trans
          ((csize_snd_le _).trans (csize_snd_le q))))
      refine h.trans ?_
      have : csize q.1.1 * (csize q.1.1 + csize q.2.1 + (q.2.2.take k).length + 3) ≤
          csize q * (3 * csize q + 3) := Nat.mul_le_mul h1 (by omega)
      omega)
  have hin : PTS M fun a => ((U a, R a, B a, v a), T a, List.range ((B a).length - 1)) :=
    (hU.pair (hR.pair (hB.pair hv))).pair (hT.pair (PTS.range' ((PTS.length' hB).sub
      (PTS.const 1))))
  exact (hin.comp hfold).of_eq fun _ => arcsFold_eq _ _ _ _ _

end Ops

end HasseJump
