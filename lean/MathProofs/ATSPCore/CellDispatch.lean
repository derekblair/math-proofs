import MathProofs.ATSPCore.CellFallback
import MathProofs.ATSPCore.CellFront

/-! The continuation of the recovery on one store of cells. After the front end has found
a core, a counter writes the size of the core as a unary row, and chains of tests on that
row and on the decoded depth row raise a flag when the complement of the core is small for
the capped depth. With the flag up, a chain of tests on the depth row runs the
optimization kit of the capped depth. Otherwise the fallback runs on its own cells and
reads the prices from the data cells of the front end. With at most one label the
continuation writes the literal zero, and without a core the answer is absent.

The fallback, the counter, the tests and the literal are proved on cells. The optimization
kits are not: they are the controller of the optimization schedule, and `Optimizes` states
exactly what is assumed of them. -/
noncomputable section
namespace ATSPCore.Cells
open Finset Circuit
open scoped Classical

/-- The cells of the selection: the unary size of the found core, the scratch cell of the
counter and the flag. -/
inductive Tally
  | count (i : ℕ)
  | tick
  | big
  deriving DecidableEq

variable (V I : Type) [Fintype V] [Fintype I] (b e : ℕ)

local notation "n₀" => Fintype.card V

/-- The store of the recovery: the front end, the fallback and the selection. -/
abbrev RunCell := Cell V I b ⊕ (FallCell V b e ⊕ Tally)

set_option synthInstance.maxSize 256

variable {V I b e}

/-- The cells of the fallback in the store. Its prices are the data of the front end. -/
def fallAt : FallCell V b e → RunCell V I b e
  | .word z => .inr (.inl (.word z))
  | .price u v i => .inl (.inl (.input (.inl (u,v,i))))
  | .close l => .inr (.inl (.close l))
  | .sum l => .inr (.inl (.sum l))
  | .out l => .inr (.inl (.out l))
  | .best l => .inr (.inl (.best l))

/-- The answer block: the value kept by the fallback. -/
def answerAt (l : Circuit.Lane e) : RunCell V I b e := .inr (.inl (.best l))

/-- The decoded depth row of the front end. -/
def depthAt (i : ℕ) : RunCell V I b e := .inl (.inr (.depthRow i))

/-- The unary size of the found core. -/
def countAt (i : ℕ) : RunCell V I b e := .inr (.inr (.count i))

/-- The found mask. -/
def resultAt (v : V) : RunCell V I b e := .inl (.inl (.result v))

/-- The prepared ports. -/
def portAt (o : Emit.Outlet V I b) : RunCell V I b e := .inl (.inr (.port o))

/-- The scratch cell of the counter. -/
def tickAt : RunCell V I b e := .inr (.inr .tick)

/-- The flag of the optimization. -/
def bigAt : RunCell V I b e := .inr (.inr .big)

/-- The success cell of the search. -/
def foundAt : RunCell V I b e := .inl (.inl .found)

section Program
variable [DecidableEq V]

variable (I b e) in
/-- Count the found core into the unary row. -/
def tallyCmd (o : Emit.Order V) : Cmd (RunCell V I b e) :=
  countCmd countAt tickAt n₀ o.items resultAt

variable (V I b e) in
/-- Raise the flag when `(t+1)(n-p) < p` for the capped depth `t` and the size `p` of the
core: chains of tests on the two rows select the constant. -/
def flagCmd : Cmd (RunCell V I b e) :=
  pickCmd depthAt (fun t => pickCmd countAt (fun p => put (decide ((t+1)*(n₀-p) < p)) bigAt) 0 n₀)
    0 (n₀-1)

variable (I) in
/-- The fallback with the first label of the order as anchor, after clearing its zero
cell. -/
def fallFirst (o : Emit.Order V) (c : Arithmetic e) (j : ℕ) : Cmd (RunCell V I b e) :=
  match o.items with
  | [] => .nop
  | a :: _ => .seq (put false (fallAt (.word .zero))) ((fallCmd o c n₀ j a).rename fallAt)

/-- The continuation after a found core: with at least two labels, the optimization kit
of the capped depth when the flag is up and the fallback otherwise; the literal zero for
at most one label. -/
def continueCmd (o : Emit.Order V) (c : Arithmetic e) (j : ℕ)
    (opt : ℕ → Cmd (RunCell V I b e)) : Cmd (RunCell V I b e) :=
  if 1 < n₀ then
    .seq (tallyCmd I b e o) (.seq (flagCmd V I b e)
      (.test bigAt (pickCmd depthAt opt 0 (n₀-1)) (fallFirst I o c j)))
  else each (lanes e) fun l => put l.isNone (answerAt l)

variable [Emit.Enum V] [Emit.Enum I] [DecidableEq I]

/-- The recovery on cells: the front end, then the continuation after a found core and the
absent value otherwise. -/
def recoverCmd (o : Emit.Order V) (J K : ℕ) (c : Arithmetic e) (j : ℕ)
    (opt : ℕ → Cmd (RunCell V I b e)) : Cmd (RunCell V I b e) :=
  .seq ((frontCmd V I b o J K).rename Sum.inl)
    (.test foundAt (continueCmd o c j opt) (clearScalar answerAt))

end Program

/-- The steps of the continuation besides the optimization kit: the counter, the two
chains of tests, the flag test and the fallback, and the test on the success cell. -/
def contFee (n e j : ℕ) := n*(2*n) + 4*n + e + 8 + fallTime n e j

section Simulation
variable [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]

/-- The optimization kits on cells, one per capped depth: from a store whose data cells
hold an instance with at least two labels and whose ports hold the prepared packet and the
prices of a found core with a small complement, the kit of the capped depth writes the
packed streamed optimum into the answer block within `T` steps of that depth. This is the
controller of the optimization schedule on cells. It is not built here. -/
def Optimizes (opt : ℕ → Cmd (RunCell V I b e)) (T : ℕ → ℕ) : Prop :=
  ∀ (a : Instance V I b) (L m : ℕ) (S : Finset V) (s : Store (RunCell V I b e)),
    1 < n₀ → Loaded V I b a (fun z => s (.inl z)) → Fits (a.N.Admits a.w L) univ m S →
    (cap V L + 1) * (univ \ S).card < S.card →
    Emit.unpackData (fun o => s (portAt o)) =
      (Meter.fitted a S (a.N.low a.w) a.w a.price).packet →
    Emit.unpackPrices (fun o => s (portAt o)) = Meter.prices b a.w →
    ∃ s' u, Runs (opt (cap V L)) s s' u ∧ u ≤ T (cap V L) ∧
      ∀ l, s' (answerAt l) =
        packed e (Stream.optimize (a.N.overlay a.w S (a.N.low a.w) a.w) S (cap V L)) l

/-- The store after the front end has found the core `S`: the data, the decoded depth
row, the found mask and the prepared ports. -/
structure Found (a : Instance V I b) (L m : ℕ) (S : Finset V) (s : Store (RunCell V I b e)) :
    Prop where
  loaded : Loaded V I b a fun z => s (.inl z)
  rows : ∀ j < n₀-1, s (depthAt j) = decide (j < L)
  mask : ∀ v, s (resultAt v) = decide (v ∈ S)
  fits : Fits (a.N.Admits a.w L) univ m S
  data : Emit.unpackData (fun o => s (portAt o)) =
    (Meter.fitted a S (a.N.low a.w) a.w a.price).packet
  prices : Emit.unpackPrices (fun o => s (portAt o)) = Meter.prices b a.w

omit [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I] in
lemma fallAt_injective : Function.Injective (fallAt : FallCell V b e → RunCell V I b e) := by
  intro x y h
  cases x <;> cases y <;> simp_all [fallAt]

omit [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I] in
/-- The literal zero. -/
lemma packed_zero (l : Circuit.Lane e) : packed e (some 0) l = l.isNone := by
  cases l with
  | none => rfl
  | some i => simp [packed,digit_zero]

omit [Emit.Enum V] [Emit.Enum I] [DecidableEq I] in
/-- After a found core, the continuation writes the packed value of the dispatch: the
literal zero, the streamed optimum of the kit or the fallback. -/
theorem continue_run (o : Emit.Order V) (c : Arithmetic e) {j : ℕ} (hj : n₀ - 1 ≤ 2^j)
    (width : (n₀ : ℤ) * 2^b < 2^e) {opt : ℕ → Cmd (RunCell V I b e)} {T : ℕ → ℕ}
    (hopt : Optimizes opt T) {a : Instance V I b} {L m : ℕ} {S : Finset V}
    (s : Store (RunCell V I b e)) (h : Found a L m S s) :
    ∃ s' u, Runs (continueCmd o c j opt) s s' u ∧ u + 1 ≤ contFee n₀ e j + T (cap V L) ∧
      ∀ l, s' (answerAt l) = packed e (dispatch a.N a.w S L (a.N.low a.w) a.w) l := by
  unfold continueCmd
  by_cases hn : 1 < n₀
  swap
  · -- at most one label: the literal zero
    rw [ite_eq_right hn]
    obtain ⟨s',r,v,-⟩ := each_gates (lanes e) (fun l _ _ => l.isNone) answerAt answerAt
      answerAt (lanes_nodup e) (fun l _ l' _ ne => by simp [answerAt,ne]) s
    refine ⟨s',_,r,by rw [lanes_length]; unfold contFee; omega,fun l => ?_⟩
    rw [v l (mem_lanes l)]
    unfold dispatch
    rw [dite_eq_right hn]
    exact (packed_zero l).symm
  rw [ite_eq_left hn]
  have nt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  -- count the core
  obtain ⟨s₁,u₁,r₁,b₁,v₁,k₁⟩ := count_run (row := countAt (I := I) (b := b) (e := e))
    (t := tickAt) (bit := resultAt) (fun i j h => by simpa [countAt] using h) n₀ o.items
    (fun v _ => ⟨fun i j h => by simpa [countAt] using h,by simp [countAt,tickAt],
      by simp [countAt,resultAt],by simp [tickAt,resultAt]⟩) s
  have hp : places (fun v => s (resultAt v)) o.items = S.card := by
    rw [show (fun v => s (resultAt v)) = fun v => decide (v ∈ S) from funext h.mask]
    exact places_mask o S
  rw [hp] at v₁
  rw [o.count] at b₁
  have keep₁ (z : RunCell V I b e) (hz : ∀ i, z ≠ countAt i) (ht : z ≠ tickAt) : s₁ z = s z :=
    k₁ z (fun i _ => hz i) ht
  -- raise the flag
  let t := cap V L
  let p := S.card
  have hpn : p ≤ n₀ := card_le_univ S
  set s₂ := Function.update s₁ bigAt (decide ((t+1)*(n₀-p) < p)) with hs₂
  have put₂ : Runs (put (decide ((t+1)*(n₀-p) < p)) bigAt) s₁ s₂ 1 := Runs.gate _ _ _ _ s₁
  obtain ⟨t₁,ht₁,inner⟩ := pick_run countAt
    (fun p' => put (decide ((t+1)*(n₀-p') < p')) (bigAt (V := V) (I := I) (b := b) (e := e)))
    p n₀ 0 s₁ s₂ 1 (Nat.zero_le _) (fun i _ hi => v₁ i (by omega))
    (by rw [Nat.zero_add,min_eq_left hpn]; exact put₂)
  have rows₁ (i : ℕ) (hi : i < n₀ - 1) : s₁ (depthAt i) = decide (i < L) := by
    rw [keep₁ _ (fun _ => by simp [depthAt,countAt]) (by simp [depthAt,tickAt])]
    exact h.rows i hi
  obtain ⟨t₂,ht₂,flag⟩ := pick_run depthAt
    (fun t' => pickCmd countAt
      (fun p' => put (decide ((t'+1)*(n₀-p') < p')) (bigAt (V := V) (I := I) (b := b) (e := e)))
      0 n₀) L (n₀-1) 0 s₁ s₂ (1+t₁) (Nat.zero_le _) (fun i _ hi => rows₁ i (by omega))
    (by rw [Nat.zero_add]; exact inner)
  have keep₂ (z : RunCell V I b e) (hz : ∀ i, z ≠ countAt i) (ht : z ≠ tickAt) (hb : z ≠ bigAt) :
      s₂ z = s z := by
    rw [hs₂,Function.update_of_ne hb]
    exact keep₁ z hz ht
  have rows₂ (i : ℕ) (hi : i < n₀ - 1) : s₂ (depthAt i) = decide (i < L) := by
    rw [keep₂ _ (fun _ => by simp [depthAt,countAt]) (by simp [depthAt,tickAt])
      (by simp [depthAt,bigAt])]
    exact h.rows i hi
  have front₂ : (fun z => s₂ (.inl z)) = fun z => s (.inl z) :=
    funext fun z => keep₂ _ (fun _ => by simp [countAt]) (by simp [tickAt]) (by simp [bigAt])
  have ports₂ : (fun o => s₂ (portAt o)) = fun o => s (portAt o) :=
    funext fun o => keep₂ _ (fun _ => by simp [portAt,countAt]) (by simp [portAt,tickAt])
      (by simp [portAt,bigAt])
  have sdiff : (univ \ S).card = n₀ - p := card_univ_sdiff S
  have flag₂ : s₂ bigAt = decide ((cap V L + 1) * (univ \ S).card < S.card) := by
    rw [sdiff,hs₂]
    exact Function.update_self ..
  by_cases big : (cap V L + 1) * (univ \ S).card < S.card
  · -- the optimization kit of the capped depth
    have hb : s₂ bigAt = true := by rw [flag₂]; exact decide_eq_true big
    obtain ⟨s₃,u₃,r₃,b₃,v₃⟩ := hopt a L m S s₂ hn (by rw [front₂]; exact h.loaded) h.fits big
      (by rw [ports₂]; exact h.data) (by rw [ports₂]; exact h.prices)
    obtain ⟨t₃,ht₃,r₃'⟩ := pick_run depthAt opt L (n₀-1) 0 s₂ s₃ u₃ (Nat.zero_le _)
      (fun i _ hi => rows₂ i (by omega)) (by rw [Nat.zero_add]; exact r₃)
    refine ⟨s₃,_,r₁.seq (flag.seq (Runs.yes hb r₃')),?_,fun l => ?_⟩
    · unfold contFee
      omega
    rw [v₃ l]
    unfold dispatch
    rw [dite_eq_left hn]
    split
    · rfl
    next no => exact absurd (by convert big) no
  -- the fallback, anchored at the first label
  have hb : s₂ bigAt = false := by rw [flag₂]; exact decide_eq_false big
  obtain ⟨a₀,rest,ho⟩ : ∃ a₀ rest, o.items = a₀ :: rest := by
    cases e : o.items with
    | nil =>
      have := o.count
      rw [e] at this
      simp at this
      omega
    | cons a₀ rest => exact ⟨a₀,rest,rfl⟩
  have fall_eq : (fallFirst (b := b) I o c j : Cmd (RunCell V I b e)) =
      .seq (put false (fallAt (.word .zero))) ((fallCmd o c n₀ j a₀).rename fallAt) := by
    unfold fallFirst
    rw [ho]
  set s₃ := Function.update s₂ (fallAt (.word .zero)) false with hs₃
  have put₃ : Runs (put false (fallAt (I := I) (.word .zero))) s₂ s₃ 1 := Runs.gate _ _ _ _ s₂
  have priced : Priced a.w fun x => s₃ (fallAt x) := by
    refine ⟨by rw [hs₃]; exact Function.update_self ..,fun u v i => ?_⟩
    have ne : (fallAt (FallCell.price u v i) : RunCell V I b e) ≠ fallAt (.word .zero) :=
      fun h => by cases fallAt_injective h
    rw [hs₃,Function.update_of_ne ne,keep₂ _ (fun _ => by simp [fallAt,countAt])
      (by simp [fallAt,tickAt]) (by simp [fallAt,bigAt])]
    exact h.loaded.input (.inl (u,v,i))
  obtain ⟨sf,uf,rf,bf,-,vf⟩ := fall_run o c a.price width hj a₀ _ priced
  obtain ⟨s₄,r₄,e₄,-⟩ := Runs.rename fallAt_injective rf s₃ fun _ => rfl
  have r₅ : Runs (fallFirst I o c j) s₂ s₄ (1+uf) := by
    rw [fall_eq]
    exact put₃.seq r₄
  refine ⟨s₄,_,r₁.seq (flag.seq (Runs.no hb r₅)),?_,fun l => ?_⟩
  · unfold contFee
    omega
  have ans : s₄ (answerAt l) = sf (.best l) := e₄ (.best l)
  rw [ans,vf l,Fallback.hopSolve_eq a.w hj]
  unfold dispatch
  rw [dite_eq_left hn]
  split
  next yes => exact absurd (by convert yes) big
  rw [Fallback.minimum_unique a.w (Fallback.optimum a.w a₀) (Fallback.optimum a.w _)]

/-- The recovery on cells: the front end on the data and the two words, then the
continuation. The answer block holds the packed result of the dispatch after the search
for the decoded depth and budget, which is optimal if a core fits and absent otherwise. -/
theorem recover_run (o : Emit.Order V) (J K : ℕ) (c : Arithmetic e) {j : ℕ}
    (hj : n₀ - 1 ≤ 2^j) (width : (n₀ : ℤ) * 2^b < 2^e) {opt : ℕ → Cmd (RunCell V I b e)}
    {T : ℕ → ℕ} (hopt : Optimizes opt T) (a : Instance V I b) (s : Store (RunCell V I b e))
    (h : Loaded V I b a fun z => s (.inl z)) :
    let depth := (depthWord V I b J).map fun z => s (.inl z)
    let budget := (budgetWord V I b K).map fun z => s (.inl z)
    let t := cap V (Meter.number depth)
    let d := min (Meter.number budget) n₀
    let g := obstructionGates n₀ (Fintype.card I) b t
    let r := (searchBits o (oracleNet V I b t) (fields a) (Meter.number budget)).value
    ∃ s' u, Runs (recoverCmd o J K c j opt) s s' u ∧
      (∀ l, s' (answerAt l) = packed e (optimizeAfter a (Meter.number depth) r) l) ∧
      (if ∃ S, Fits (a.N.Admits a.w (Meter.number depth)) univ (Meter.number budget) S then
        Answer a.w (optimizeAfter a (Meter.number depth) r)
      else optimizeAfter a (Meter.number depth) r = none) ∧
      u ≤ frontFee n₀ (Fintype.card I) b J K + (7*n₀+7) * time n₀ g t d + contFee n₀ e j +
        T t := by
  intro depth budget t d g r
  obtain ⟨s₀,u₀,r₀,ans₀,sa₀,ld₀,rows₀,ports₀,b₀⟩ := front_run o J K a _ h
  obtain ⟨s₁,r₁,e₁,-⟩ := Runs.rename Sum.inl_injective r₀ s fun _ => rfl
  have hr : r = frontAnswer V I b s₀ := ans₀.symm
  have b₀' : u₀ ≤ frontFee n₀ (Fintype.card I) b J K + (7*n₀+7) * time n₀ g t d := b₀
  have spec : if ∃ S, Fits (a.N.Admits a.w (Meter.number depth)) univ (Meter.number budget) S
      then Answer a.w (optimizeAfter a (Meter.number depth) r)
      else optimizeAfter a (Meter.number depth) r = none := by
    rw [hr]
    exact after_search sa₀
  cases hf : s₀ (.inl .found)
  · -- no core: the absent value
    have none₀ : frontAnswer V I b s₀ = none := by simp [frontAnswer,answer,hf]
    obtain ⟨s₂,r₂,v₂,-⟩ := clearScalar_run (out := answerAt (V := V) (I := I) (b := b) (e := e))
      (fun l l' h => by simpa [answerAt] using h) s₁
    refine ⟨s₂,_,r₁.seq (Runs.no (by rw [foundAt,e₁]; exact hf) r₂),fun l => ?_,spec,?_⟩
    · rw [v₂,hr,none₀]
      rfl
    unfold contFee
    omega
  -- a found core
  have some₀ : frontAnswer V I b s₀ = some fun v => s₀ (.inl (.result v)) := by
    simp [frontAnswer,answer,hf]
  have sa := sa₀
  rw [some₀] at sa
  obtain ⟨S,hS,fit⟩ := sa
  have sub : subsetOf (fun v => s₀ (.inl (.result v))) = S := by rw [hS,unpack]
  obtain ⟨pd,pp⟩ := ports₀ _ some₀
  rw [sub] at pd
  have found : Found a (Meter.number depth) (Meter.number budget) S s₁ := by
    refine ⟨?_,fun i hi => ?_,fun v => ?_,fit,?_,?_⟩
    · have : (fun z => s₁ (.inl z)) = s₀ := funext e₁
      rw [this]
      exact ld₀
    · rw [depthAt,e₁]
      exact rows₀ i hi
    · rw [resultAt,e₁,congrFun hS v]
      exact decide_eq_decide.mpr Iff.rfl
    · have : (fun o => s₁ (portAt o)) = ports V I b s₀ := funext fun o => e₁ _
      rw [this]
      exact pd
    · have : (fun o => s₁ (portAt o)) = ports V I b s₀ := funext fun o => e₁ _
      rw [this]
      exact pp
  obtain ⟨s₂,u₂,r₂,b₂,v₂⟩ := continue_run o c hj width hopt s₁ found
  have b₂' : u₂ + 1 ≤ contFee n₀ e j + T t := b₂
  refine ⟨s₂,_,r₁.seq (Runs.yes (by rw [foundAt,e₁]; exact hf) r₂),fun l => ?_,spec,?_⟩
  · rw [v₂ l,hr,some₀]
    simp only [optimizeAfter,Option.bind_some,sub]
  omega

end Simulation

/-! ### Code and storage -/

section Resources
variable [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]

/-- A bound on the code of the continuation, for kits of at most `C` instructions. -/
def contCode (n e j C : ℕ) :=
  (2*n + n*(4*n+2) + 3) + n*((n+1)*2+1) + n*(C+1) + fallCode n e n j + 2*(e+2) + 8

/-- A bound on the code of the recovery. -/
def recoverCode (n a b J K e j C : ℕ) := frontCode n a b J K + contCode n e j C + 2*(e+2) + 3

omit [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq I] in
lemma continue_code (o : Emit.Order V) (c : Arithmetic e) (j : ℕ)
    {opt : ℕ → Cmd (RunCell V I b e)} {C : ℕ} (hC : ∀ t, (opt t).size ≤ C) :
    (continueCmd o c j opt).size ≤ contCode n₀ e j C := by
  unfold continueCmd contCode
  split
  next hn =>
    have tally := size_count (countAt (V := V) (I := I) (b := b) (e := e)) tickAt n₀ o.items
      resultAt
    rw [o.count] at tally
    have inner (t : ℕ) : (pickCmd (countAt (V := V) (I := I) (b := b) (e := e))
        (fun p => put (decide ((t+1)*(n₀-p) < p)) bigAt) 0 n₀).size ≤ (n₀+1)*2 :=
      (size_pick _ _ (B := 1) n₀ 0 fun _ _ _ => le_rfl).trans (by omega)
    have flag := size_pick (depthAt (V := V) (I := I) (b := b) (e := e))
      (fun t => pickCmd countAt (fun p => put (decide ((t+1)*(n₀-p) < p)) bigAt) 0 n₀)
      (n₀-1) 0 fun t _ _ => inner t
    have kits := size_pick (depthAt (V := V) (I := I) (b := b) (e := e)) opt (n₀-1) 0
      fun t _ _ => hC t
    have fall : (fallFirst (b := b) I o c j).size ≤ fallCode n₀ e n₀ j + 2 := by
      unfold fallFirst
      split
      · simp [Cmd.size]
      next a₀ _ _ =>
        have := fall_code (b := b) o c n₀ j a₀
        simp only [Cmd.size,put,size_rename]
        omega
    have e₁ : n₀ - 1 + 1 = n₀ := by omega
    rw [e₁] at flag kits
    simp only [Cmd.size,tallyCmd,flagCmd] at *
    omega
  next =>
    simp only [put,size_each_gate,lanes_length]
    omega

/-- The code of the recovery: the front end, the continuation and the absent value. -/
theorem recover_code (o : Emit.Order V) (J K : ℕ) (c : Arithmetic e) (j : ℕ)
    {opt : ℕ → Cmd (RunCell V I b e)} {C : ℕ} (hC : ∀ t, (opt t).size ≤ C) :
    (recoverCmd o J K c j opt).size ≤ recoverCode n₀ (Fintype.card I) b J K e j C := by
  have f := front_code V I b o J K
  have k := continue_code (I := I) o c j hC
  simp only [recoverCmd,Cmd.size,size_rename,size_clearScalar]
  unfold recoverCode
  omega

/-- The inputs of the recovery: those of the front end. -/
def RunInput : RunCell V I b e → Prop
  | .inl z => Input V I b z
  | .inr _ => False

/-- The cells a command mentions besides the inputs. -/
def recoverWork (p : Cmd (RunCell V I b e)) : Finset (RunCell V I b e) :=
  p.cells.filter fun z => ¬ RunInput z

/-- The cells of the selection: the count row, the depth row, the found mask, the answer
block, the scratch cell, the flag, the success cell and the zero cell of the fallback. -/
def selection (I : Type) [Fintype I] (b e : ℕ) : Finset (RunCell V I b e) :=
  (range n₀).image countAt ∪ (range n₀).image depthAt ∪ univ.image resultAt ∪
    univ.image answerAt ∪ {tickAt,bigAt,foundAt,fallAt (.word .zero)}

/-- The number of selection cells. -/
def selCells (n e : ℕ) := 3*n + e + 6

omit [Emit.Enum V] [Emit.Enum I] [DecidableEq I] in
lemma card_selection : (selection (V := V) I b e).card ≤ selCells n₀ e := by
  unfold selection selCells
  refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le)) card_image_le)) card_image_le))
    card_le_four)
  |>.trans ?_
  simp only [card_range,card_univ,Fintype.card_option,Fintype.card_fin]
  omega

/-- The cells of the continuation: the selection, the given cells of the kits and the
renamed cells of the fallback. -/
def ContRoom (j : ℕ) (kits : Finset (RunCell V I b e)) (z : RunCell V I b e) : Prop :=
  z ∈ selection (V := V) I b e ∨ z ∈ kits ∨
    ∃ x, FallRoom j (scalarGates e) n₀ x ∧ z = fallAt x

omit [Emit.Enum V] [Emit.Enum I] [DecidableEq I] in
lemma continue_uses (o : Emit.Order V) (c : Arithmetic e) (j : ℕ)
    (opt : ℕ → Cmd (RunCell V I b e)) :
    (continueCmd o c j opt).Uses (ContRoom j ((range n₀).biUnion fun t => (opt t).cells)) := by
  have sel {z : RunCell V I b e} (h : z ∈ selection (V := V) I b e) :
      ContRoom j ((range n₀).biUnion fun t => (opt t).cells) z := .inl h
  have answer (l : Circuit.Lane e) := sel (z := answerAt l) (by simp [selection])
  unfold continueCmd
  split
  next hn =>
    have depth (i : ℕ) (hi : i < n₀) := sel (z := depthAt i) (mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hi))))))
    have count (i : ℕ) (hi : i < n₀) := sel (z := countAt i) (mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_range.mpr hi))))))
    have big := sel (z := bigAt) (by simp [selection])
    refine ⟨uses_count (fun i hi => count i hi) (sel (by simp [selection]))
        (fun v => sel (by simp [selection])),
      uses_pick _ 0 (fun i _ hi => depth i (by omega)) (fun t _ _ =>
        uses_pick _ 0 (fun i _ hi => count i (by omega)) fun _ _ _ => ⟨big,big,big⟩),
      big,uses_pick _ 0 (fun i _ hi => depth i (by omega)) (fun t _ ht =>
        (uses_cells (opt t)).mono fun z hz =>
          .inr (.inl (mem_biUnion.mpr ⟨t,mem_range.mpr (by omega),hz⟩))),?_⟩
    unfold fallFirst
    split
    · trivial
    next a₀ _ _ =>
      have zero := sel (z := fallAt (.word .zero)) (by simp [selection])
      exact ⟨⟨zero,zero,zero⟩,uses_rename ((uses_fall o c n₀ j a₀).mono fun x hx =>
        .inr (.inr ⟨x,hx,rfl⟩))⟩
  next => exact uses_each.mpr fun l _ => ⟨answer l,answer l,answer l⟩

/-- Besides the inputs, the recovery mentions the cells of the front end, of the fallback
and of the selection, and the cells of the kits. -/
theorem recover_room (o : Emit.Order V) (J K : ℕ) (c : Arithmetic e) (j : ℕ)
    (opt : ℕ → Cmd (RunCell V I b e)) :
    (recoverWork (recoverCmd o J K c j opt)).card ≤
      frontCells n₀ (Fintype.card I) b + fallCells n₀ e n₀ j + selCells n₀ e +
        ∑ t ∈ range n₀, (opt t).cells.card := by
  let A := (frontWork V I b (frontCmd V I b o J K)).image
    (Sum.inl : Cell V I b → RunCell V I b e)
  let B := (fallList (b := b) (e := e) o n₀ j (scalarGates e)).toFinset.image
    (fallAt (I := I))
  let C := selection (V := V) I b e
  let D := (range n₀).biUnion fun t => (opt t).cells
  have sub : recoverWork (recoverCmd o J K c j opt) ⊆ A ∪ B ∪ C ∪ D := by
    intro z hz
    obtain ⟨hz,ni⟩ := mem_filter.mp hz
    simp only [recoverCmd,Cmd.cells,cells_rename,mem_union,mem_insert,mem_image] at hz
    simp only [mem_union]
    rcases hz with ⟨y,hy,rfl⟩|rfl|hz|hz
    · exact .inl (.inl (.inl (mem_image_of_mem _ (mem_filter.mpr ⟨hy,ni⟩))))
    · exact .inl (.inr (by simp [C,selection]))
    · rcases (continue_uses o c j opt).cells z hz with h|h|⟨x,hx,rfl⟩
      · exact .inl (.inr h)
      · exact .inr h
      refine .inl (.inl (.inr (mem_image_of_mem _ (List.mem_toFinset.mpr
        (mem_fallList o n₀ hx fun u v i hxe => ni ?_)))))
      subst hxe
      trivial
    · exact .inl (.inr ((uses_clearScalar (Q := (· ∈ C))
        fun l => by simp [C,selection]).cells z hz))
  have hA : A.card ≤ frontCells n₀ (Fintype.card I) b :=
    card_image_le.trans (front_room V I b o J K)
  have hB : B.card ≤ fallCells n₀ e n₀ j :=
    card_image_le.trans ((List.toFinset_card_le _).trans (length_fallList o n₀ j).le)
  have hC : C.card ≤ selCells n₀ e := card_selection
  have hD : D.card ≤ ∑ t ∈ range n₀, (opt t).cells.card := card_biUnion_le
  have u := card_union_le (A ∪ B ∪ C) D
  have u₁ := card_union_le (A ∪ B) C
  have u₂ := card_union_le A B
  have := card_le_card sub
  omega

end Resources

/-! ### The recovery with its own parameters -/

/-- The width of the answer block: every closed path fits. -/
def recoverWidth (n b : ℕ) := b + Nat.clog 2 n + 1

/-- The depth of the midpoint evaluator in the fallback. -/
def recoverDepth (n : ℕ) := Nat.clog 2 (n - 1)

section Bundle
variable [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]

/-- The recovery on cells for word lengths `J` and `K`, with the arithmetic units of the
answer width and the evaluator depth of the labels. Given optimization kits on cells as in
`Optimizes`, of at most `C` instructions each: code polynomial in the dimensions and `C`,
polynomially many cells besides the inputs and the cells of the kits, and the run of
`recover_run`, whose answer is optimal if a core fits and absent otherwise. -/
theorem cell_recover (o : Emit.Order V) (J K : ℕ)
    (opt : ℕ → Cmd (RunCell V I b (recoverWidth n₀ b))) (T : ℕ → ℕ) {C : ℕ}
    (hC : ∀ t, (opt t).size ≤ C) (hopt : Optimizes opt T) :
    let e := recoverWidth n₀ b
    let j := recoverDepth n₀
    (recoverCmd o J K (arithmetic e) j opt).size ≤
      recoverCode n₀ (Fintype.card I) b J K e j C ∧
    (recoverWork (recoverCmd o J K (arithmetic e) j opt)).card ≤
      frontCells n₀ (Fintype.card I) b + fallCells n₀ e n₀ j + selCells n₀ e +
        ∑ t ∈ range n₀, (opt t).cells.card ∧
    ∀ (a : Instance V I b) (s : Store (RunCell V I b e)), Loaded V I b a (fun z => s (.inl z)) →
      let depth := (depthWord V I b J).map fun z => s (.inl z)
      let budget := (budgetWord V I b K).map fun z => s (.inl z)
      let t := cap V (Meter.number depth)
      let d := min (Meter.number budget) n₀
      let g := obstructionGates n₀ (Fintype.card I) b t
      let r := (searchBits o (oracleNet V I b t) (fields a) (Meter.number budget)).value
      ∃ s' u, Runs (recoverCmd o J K (arithmetic e) j opt) s s' u ∧
        (∀ l, s' (answerAt l) = packed e (optimizeAfter a (Meter.number depth) r) l) ∧
        (if ∃ S, Fits (a.N.Admits a.w (Meter.number depth)) univ (Meter.number budget) S then
          Answer a.w (optimizeAfter a (Meter.number depth) r)
        else optimizeAfter a (Meter.number depth) r = none) ∧
        u ≤ frontFee n₀ (Fintype.card I) b J K + (7*n₀+7) * time n₀ g t d + contFee n₀ e j +
          T t :=
  ⟨recover_code o J K _ _ hC,recover_room o J K _ _ opt,
    fun a s h => recover_run o J K _ (Nat.le_pow_clog (by norm_num) _) (fall_width n₀ b) hopt a s h⟩

end Bundle

end ATSPCore.Cells
