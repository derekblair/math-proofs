import MathProofs.HasseJump.BinaryCost

/-! # Binary implementation of the four weighted table operations -/
namespace HasseJump.Binary
open HasseTreedepth Param
variable {M : CostModel} {α : Type} [Code α]

abbrev Rows := List (State × Word)
def decode (T : Rows) : Table := T.map fun e => (e.1, value e.2)

def start (U : List State) : Rows :=
  (U.filter fun s => s.ib.all not && s.ob.all not).map fun s => (s, [])

def shrink (T : Rows) : Rows := T.map fun e => (forget e.1, e.2)

theorem decode_start (U : List State) : decode (start U) = init U := by
  simp [decode, start, init, Function.comp_def, value]

theorem decode_shrink (T : Rows) : decode (shrink T) = forgetTab (decode T) := by
  simp [decode, shrink, forgetTab, Function.comp_def]

theorem pts_start {U : α → List State} (hU : PTS M U) : PTS M fun a => start (U a) := by
  have hall : ∀ {β : Type} [Code β] {L : β → List Bool}, PTS M L → PTS M fun b => (L b).all not :=
    fun hL => (pts_allB hL (PTS.not' PTS.snd)).of_eq fun _ => rfl
  exact (PTS.map₂ (PTS.filter₂ hU ((hall (pts_ib PTS.snd)).and' (hall (pts_ob PTS.snd))))
    (PTS.snd.pair (PTS.const []))).of_eq fun _ => rfl

theorem pts_shrink {T : α → Rows} (hT : PTS M T) : PTS M fun a => shrink (T a) :=
  (PTS.map₂ hT ((pts_forget (PTS.snd.fst')).pair PTS.snd.snd')).of_eq fun _ => rfl

def joinCands (T T' : Rows) (s : State) : List Word :=
  T.flatMap fun e =>
    (T'.filter fun e' => compat e.1 e'.1 && stateEq (merge e.1 e'.1) s).map fun e' => add e.2 e'.2

theorem pts_joinCands {T T' : α → Rows} {f : α → State} (hT : PTS M T) (hT' : PTS M T')
    (hf : PTS M f) : PTS M fun a => joinCands (T a) (T' a) (f a) := by
  have hP : PTS M fun q : (α × (State × Word)) × (State × Word) =>
      compat q.1.2.1 q.2.1 && stateEq (merge q.1.2.1 q.2.1) (f q.1.1) :=
    (pts_compat PTS.fst.snd'.fst' PTS.snd.fst').and'
      (pts_stateEq (pts_merge PTS.fst.snd'.fst' PTS.snd.fst') (pts_up (pts_up hf)))
  have hF : PTS M fun q : α × (State × Word) =>
      ((T' q.1).filter fun e' => compat q.2.1 e'.1 && stateEq (merge q.2.1 e'.1) (f q.1)).map
        fun e' => add q.2.2 e'.2 :=
    PTS.map₂ (PTS.filter₂ (pts_up hT') hP) (pts_add PTS.fst.snd'.snd' PTS.snd.snd')
  exact (PTS.flatMap₂ hT hF).of_eq fun _ => rfl

/-- The entry of a step for the state `s`, from the list of candidate values. -/
def bestEntry (s : State) (l : List Word) : List (State × Word) :=
  bif decide (0 < l.length) then [(s, best l)] else []

theorem pts_bestEntry {f : α → State} {L : α → List Word} (hf : PTS M f) (hL : PTS M L) :
    PTS M fun a => bestEntry (f a) (L a) :=
  PTS.cond' (PTS.of_bool (PTS.lt' (PTS.const 0) (PTS.length' hL)).1)
    (PTS.cons' (hf.pair (hL.comp pts_best)) (PTS.const [])) (PTS.const [])


def combine (U : List State) (T R : Rows) : Rows :=
  U.flatMap fun s => bestEntry s (joinCands T R s)

theorem pts_combine {U : α → List State} {T R : α → Rows} (hu : PTS M U)
    (ht : PTS M T) (hr : PTS M R) : PTS M fun a => combine (U a) (T a) (R a) :=
  PTS.flatMap₂ hu (pts_bestEntry PTS.snd
    (pts_joinCands (pts_up ht) (pts_up hr) PTS.snd))

def arcVals (w : Word) (pa pb : ℕ) (T : Rows) (s : State) : List Word :=
  (T.filter fun e => stateEq e.1 s && decide (s.g.getD pa 0 < s.g.getD pb 0)).map Prod.snd ++
  (T.filter fun e => stateEq e.1 ⟨s.g, clearBit s.ib pb, clearBit s.ob pa⟩ &&
      s.ib.getD pb false && s.ob.getD pa false &&
      decide (e.1.g.getD pa 0 = e.1.g.getD pb 0)).map fun e => add e.2 w

theorem pts_arcVals {w : α → Word} (hw : PTS M w) {PA PB : α → ℕ} {T : α → Rows} {f : α → State} (hPA : PTS M PA)
    (hPB : PTS M PB) (hT : PTS M T) (hf : PTS M f) :
    PTS M fun a => arcVals (w a) (PA a) (PB a) (T a) (f a) := by
  have hsg : PTS M fun q : α × (State × Word) => (f q.1).g := pts_g (pts_up hf)
  have h1 : PTS M fun q : α × (State × Word) =>
      stateEq q.2.1 (f q.1) && decide ((f q.1).g.getD (PA q.1) 0 < (f q.1).g.getD (PB q.1) 0) :=
    (pts_stateEq PTS.snd.fst' (pts_up hf)).and'
      (PTS.of_bool (PTS.lt' (PTS.getD' hsg (pts_up hPA) 0) (PTS.getD' hsg (pts_up hPB) 0)).1)
  have hs' : PTS M fun q : α × (State × Word) =>
      (⟨(f q.1).g, clearBit (f q.1).ib (PB q.1), clearBit (f q.1).ob (PA q.1)⟩ : State) :=
    pts_mk hsg (pts_clearBit (pts_ib (pts_up hf)) (pts_up hPB))
      (pts_clearBit (pts_ob (pts_up hf)) (pts_up hPA))
  have heg : PTS M fun q : α × (State × Word) => q.2.1.g := pts_g PTS.snd.fst'
  have h2 : PTS M fun q : α × (State × Word) =>
      stateEq q.2.1 ⟨(f q.1).g, clearBit (f q.1).ib (PB q.1), clearBit (f q.1).ob (PA q.1)⟩ &&
        (f q.1).ib.getD (PB q.1) false && (f q.1).ob.getD (PA q.1) false &&
        decide (q.2.1.g.getD (PA q.1) 0 = q.2.1.g.getD (PB q.1) 0) :=
    (((pts_stateEq PTS.snd.fst' hs').and' (PTS.getD' (pts_ib (pts_up hf)) (pts_up hPB) false)).and'
      (PTS.getD' (pts_ob (pts_up hf)) (pts_up hPA) false)).and'
      (PTS.eq' (PTS.getD' heg (pts_up hPA) 0) (PTS.getD' heg (pts_up hPB) 0))
  exact (PTS.append' (PTS.map₂ (PTS.filter₂ hT h1) PTS.snd.snd')
    (PTS.map₂ (PTS.filter₂ hT h2) (pts_add PTS.snd.snd' (pts_up hw)))).of_eq fun _ => rfl


def introduce (w : Word) (U : List State) (i j : ℕ) (T : Rows) : Rows :=
  U.flatMap fun s => bestEntry s (arcVals w i j T s)

theorem pts_introduce {w : α → Word} {U : α → List State} {i j : α → ℕ} {T : α → Rows}
    (hw : PTS M w) (hu : PTS M U) (hi : PTS M i) (hj : PTS M j) (ht : PTS M T) :
    PTS M fun a => introduce (w a) (U a) (i a) (j a) (T a) :=
  PTS.flatMap₂ hu (pts_bestEntry PTS.snd
    (pts_arcVals (pts_up hw) (pts_up hi) (pts_up hj) (pts_up ht) PTS.snd))

theorem decode_entry (s : State) (l : List Word) :
    decode (bestEntry s l) = HasseJump.bestEntry s (l.map value) := by
  unfold bestEntry HasseJump.bestEntry
  rw [List.length_map]
  cases decide (0 < l.length) <;> simp [decode, value_best]

theorem decode_flat (U : List State) (f : State → List Word) :
    decode (U.flatMap fun s => bestEntry s (f s)) =
      U.flatMap fun s => HasseJump.bestEntry s ((f s).map value) := by
  unfold decode
  rw [List.map_flatMap]
  exact congrArg (fun g => U.flatMap g) (funext fun s => decode_entry s (f s))

theorem decode_combine (U : List State) (T R : Rows) :
    decode (combine U T R) = join U (decode T) (decode R) := by
  rw [combine, decode_flat, join_eq_flatMap]
  simp [joinCands, HasseJump.joinCands, decode, List.map_flatMap, List.flatMap_map,
    List.filter_map, Function.comp_def, value_add]

theorem decode_introduce (w : Word) (U : List State) (i j : ℕ) (T : Rows) :
    decode (introduce w U i j T) = weightedArcStep (value w) U i j (decode T) := by
  rw [introduce, decode_flat]
  simp only [List.map_append, List.map_map, arcVals, weightedArcStep, decode, List.filter_map, Function.comp_def, value_add,
    HasseJump.bestEntry, beq_nat_eq_decide]

end HasseJump.Binary
