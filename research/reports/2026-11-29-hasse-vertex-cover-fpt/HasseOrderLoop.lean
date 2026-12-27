import HasseOrderSetup
import HasseCensusFlow

/-! The order stage of the controller. One register file serves the greedy
cover, the setup of the order sweep, the sweep with its table oracle and the
census flow. Shared stacks carry the core list, the number of labels, the
table, the current tuple, the digit bound, the length of the core and the
census; every component keeps its other stacks apart. The body of the sweep
takes the census of the current order, runs a consumer `k` on it and drops
it. `loop_runs` proves that the loop folds the consumer over the core orders
in the order of the sweep. `orders_runs` runs the greedy cover and the setup
before the loop, from the encoded input, and clears the shared stacks after
it, so that only the consumer's stack changes. `orders_total` shows that a
consumer that adds the evaluator's term of each core order to an encoded
value leaves the encoded total `Exec.total`. -/
namespace HasseCounting.Stack.Loop
open HasseVertexCoverFPT Odometer

/-! ### The register file -/

/-- Stacks of the order stage: the shared stacks, the scratch stacks of the
order sweep (`E` to `Bad`) and of its table oracle (`C'` to `Rs`), the counter
scratch of the setup, and the private stacks of the greedy cover and of the
census flow. -/
inductive Reg
  | core | width | table | word | bound | size | census
  | E | T | F | P | P' | X | Y | X' | Y' | R | Bad
  | C' | I' | T' | Rf | Ra | Rs
  | size'
  | cover (x : Cover.Reg)
  | cen (x : Census.Reg)
  deriving DecidableEq

/-- The stacks of the greedy cover. Its input and output stacks are shared. -/
def coverReg : Cover.Reg → Reg
  | .width => .width
  | .table => .table
  | .core => .core
  | x => .cover x

/-- The stacks of the census flow. Its input and output stacks are shared. -/
def cenReg : Census.Reg → Reg
  | .core => .core
  | .width => .width
  | .table => .table
  | .word => .word
  | .size => .size
  | .census => .census
  | x => .cen x

/-- A left inverse of `coverReg`. -/
def coverBack : Reg → Option Cover.Reg
  | .width => some .width
  | .table => some .table
  | .core => some .core
  | .cover x => some x
  | _ => none

/-- A left inverse of `cenReg`. -/
def cenBack : Reg → Option Census.Reg
  | .core => some .core
  | .width => some .width
  | .table => some .table
  | .word => some .word
  | .size => some .size
  | .census => some .census
  | .cen x => some x
  | _ => none

theorem coverReg_injective : Function.Injective coverReg := by
  have h : ∀ z, coverBack (coverReg z) = some z := by intro z; cases z <;> rfl
  intro x y e
  have := congrArg coverBack e
  rw [h,h] at this
  exact Option.some.inj this

theorem cenReg_injective : Function.Injective cenReg := by
  have h : ∀ z, cenBack (cenReg z) = some z := by intro z; cases z <;> rfl
  intro x y e
  have := congrArg cenBack e
  rw [h,h] at this
  exact Option.some.inj this

/-! ### Rounds of the sweep -/

/-- The number of rounds of the sweep over the core of `I`. -/
def rounds (I : Input) : ℕ := (Exec.core I).length^(Exec.core I).length

theorem rounds_pos (I : Input) : 0 < rounds I := by
  rcases Nat.eq_zero_or_pos (Exec.core I).length with e | e
  · simp [rounds,e]
  · exact pow_pos e _

/-- The tuple of round `j` of the sweep over the core of `I`. -/
def tuple (I : Input) (j : ℕ) : List ℕ :=
  unrank (Exec.core I).length (Exec.core I).length (rounds I-1-j)

/-- Whether the tuple of round `j` names a core order. -/
def valid (I : Input) (j : ℕ) : Bool := violations (lessAt (Exec.core I)) [] (tuple I j) == 0

/-- The census of the order of round `j`. -/
def roundCensus (I : Input) (j : ℕ) : List ℕ :=
  Census.census (pick (Exec.core I) (tuple I j)) (types (Exec.core I).length) (Census.vertices I)

/-- The consumer's stack after `j` rounds, starting from `a`, when round `i`
on a core order turns it into `f i` of itself. -/
def acc (I : Input) (f : ℕ → List Bool → List Bool) (a : List Bool) : ℕ → List Bool
  | 0 => a
  | j+1 => if valid I j then f j (acc I f a j) else acc I f a j

/-- The consumer's stack is a fold over the rounds that name core orders. -/
theorem acc_eq (I : Input) (f : ℕ → List Bool → List Bool) (a : List Bool) (j : ℕ) :
    acc I f a j = ((List.range j).filter (valid I)).foldl (fun b i => f i b) a := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [acc,List.range_succ,List.filter_append,List.foldl_append,← ih]
    cases hv : valid I j <;> simp [hv]

theorem tuple_lt (I : Input) (j : ℕ) : ∀ d ∈ tuple I j, d < (Exec.core I).length :=
  unrank_lt_of_pow (rounds_pos I) _

theorem length_tuple (I : Input) (j : ℕ) : (tuple I j).length = (Exec.core I).length :=
  length_unrank ..

theorem tuple_zero (I : Input) :
    tuple I 0 = List.replicate (Exec.core I).length ((Exec.core I).length-1) := by
  rw [tuple,Nat.sub_zero,rounds,start_tuple]

theorem valid_iff (I : Input) (j : ℕ) :
    valid I j = true ↔ violations (lessAt (Exec.core I)) [] (tuple I j) = 0 := by
  simp [valid]

theorem tuple_nodup {I : Input} {j : ℕ} (h : valid I j = true) : (tuple I j).Nodup := by
  have h' := (valid_iff I j).mp h
  rw [violations_nil] at h'
  exact h'.imp fun h => h.1.symm

theorem length_roundCensus (I : Input) (j : ℕ) :
    (roundCensus I j).length = types (Exec.core I).length := Census.length_census ..

theorem sum_roundCensus (I : Input) (j : ℕ) : (roundCensus I j).sum = I.n := by
  have hl : types (pick (Exec.core I) (tuple I j)).length = types (Exec.core I).length := by
    rw [length_pick _ (tuple_lt I j),length_tuple]
  have := Census.sum_partialCensus (pick (Exec.core I) (tuple I j)) (j := I.n) le_rfl
  rw [hl,Census.partialCensus_all] at this
  exact this

/-- When round `j` adds `g j` to an encoded value, the consumer's stack holds the
encoded sum of `g` over the rounds that name core orders. -/
theorem acc_sum {α : Type*} [AddCommMonoid α] (I : Input) (enc : α → List Bool) (g : ℕ → α)
    {f : ℕ → List Bool → List Bool} (hf : ∀ j x, f j (enc x) = enc (x + g j)) (x : α) (j : ℕ) :
    acc I f (enc x) j = enc (x + ∑ i ∈ Finset.range j, if valid I i then g i else 0) := by
  induction j with
  | zero => simp [acc]
  | succ j ih =>
    rw [acc,ih,Finset.sum_range_succ]
    cases hv : valid I j <;> simp [hf,add_assoc]

/-- The evaluator's sum over the core orders, as a sum over the rounds of the sweep. -/
theorem total_eq (I : Input) :
    Exec.total I = ∑ j ∈ Finset.range (rounds I),
      if valid I j then Exec.fixed (pick (Exec.core I) (tuple I j)) else 0 := by
  rw [total_rounds]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hvj : valid I j = true ↔ violations (lessAt (Exec.core I)) [] (unrank (Exec.core I).length
      (Exec.core I).length ((Exec.core I).length^(Exec.core I).length-1-j)) = 0 := valid_iff I j
  by_cases hv : valid I j = true
  · rw [ite_eq_left (hvj.mp hv),ite_eq_left hv]
    rfl
  · rw [ite_eq_right (fun h => hv (hvj.mpr h)),ite_eq_right hv]

/-- A consumer that adds the evaluator's term of each core order leaves the
encoded total of the evaluator. -/
theorem acc_total (I : Input) (enc : ℚ → List Bool) {f : ℕ → List Bool → List Bool}
    (hf : ∀ j x, f j (enc x) = enc (x + Exec.fixed (pick (Exec.core I) (tuple I j)))) :
    acc I f (enc 0) (rounds I) = enc (Exec.total I) := by
  rw [acc_sum I enc _ hf,zero_add,total_eq]

/-! ### The loop on stacks -/

variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

omit [DecidableEq K] in
theorem map_disjoint {r : Reg → K} (hr : Function.Injective r) {l m : List Reg}
    (h : ∀ x ∈ l, x ∉ m) : ∀ A ∈ l.map r, A ∉ m.map r := by
  intro A hA hA'
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hA
  obtain ⟨y,hy,e⟩ := List.mem_map.mp hA'
  exact h x hx (hr e ▸ hy)

section Flows

variable (r : Reg → K)

/-- The census of the current order, the consumer `k`, and the census dropped. -/
def body (k : Flow K) : Flow K :=
  .seq (Census.censusFlow (r ∘ cenReg)) (.seq k (dropAll (r .census)))

/-- The order sweep over the core, asking the table, with `body` as its body. -/
def loopFlow (k : Flow K) : Flow K :=
  orderSweep (r .word) (r .E) (r .bound) (r .T) (r .F) (r .P) (r .P') (r .X) (r .Y) (r .X')
    (r .Y') (r .R) (r .Bad)
    (coreOracle (r .core) (r .X) (r .Y) (r .C') (r .I') (r .T') (r .Rf) (r .width) (r .Ra)
      (r .Rs) (r .table) (r .R))
    (body r k)

/-- The greedy cover and the setup of the sweep. The setup borrows two scratch
stacks of the cover. -/
def frontFlow : Flow K :=
  .seq (Cover.coverFlow (r ∘ coverReg))
    (setupFlow (r .core) (r (.cover .counts')) (r .word) (r .bound) (r .size) (r .size')
      (r (.cover .temp)))

/-- The loop's stacks between rounds: the core list, the number of labels, the
table, a tuple, the digit bound and the length of the core. Every other stack
of the loop is empty. -/
structure Ready (I : Input) (w : List ℕ) (s : Store K) : Prop where
  core : s (r .core) = ulist (ids (Exec.core I))
  width : s (r .width) = unary I.n
  table : s (r .table) = comparisonBits I
  word : s (r .word) = ulist w
  bound : s (r .bound) = unary ((Exec.core I).length-1)
  size : s (r .size) = unary (Exec.core I).length
  empty : ∀ x, x ∉ [Reg.core,.width,.table,.word,.bound,.size] → s (r x) = []

/-- The store of round `j` of the loop started on `s`: the tuple of the round,
and the consumer's stack after the earlier rounds. After the last round the
tuple is back at its start. -/
def stage (I : Input) (s : Store K) (Acc : K) (f : ℕ → List Bool → List Bool) (j : ℕ) :
    Store K :=
  (s[r .word ↦ ulist (if j < rounds I then tuple I j else tuple I 0)])[Acc ↦ acc I f (s Acc) j]

variable {r}

theorem Ready.word_update (hr : Function.Injective r) {I : Input} {w : List ℕ} {s : Store K}
    (hs : Ready r I w s) (w' : List ℕ) : Ready r I w' (s[r .word ↦ ulist w']) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  refine ⟨?_,?_,?_,?_,?_,?_,fun x hx => ?_⟩
  · simp [hr',hs.core]
  · simp [hr',hs.width]
  · simp [hr',hs.table]
  · simp
  · simp [hr',hs.bound]
  · simp [hr',hs.size]
  · have : x ≠ .word := fun e => hx (e ▸ by simp)
    simp [hr',this,hs.empty x hx]

omit [DecidableEq K] in
theorem Ready.other {I : Input} {w : List ℕ} {s : Store K} (hs : Ready r I w s)
    [DecidableEq K] {A : K} (hA : ∀ x, r x ≠ A) (v : List Bool) : Ready r I w (s[A ↦ v]) := by
  refine ⟨?_,?_,?_,?_,?_,?_,fun x hx => ?_⟩ <;>
    rw [Function.update_of_ne (hA _)]
  · exact hs.core
  · exact hs.width
  · exact hs.table
  · exact hs.word
  · exact hs.bound
  · exact hs.size
  · exact hs.empty x hx

omit [DecidableEq K] in
theorem Ready.census {I : Input} {w : List ℕ} {s : Store K} (hs : Ready r I w s) :
    Census.Ready (r ∘ cenReg) I w s := by
  have h : ∀ x ∈ Census.scratch, cenReg x ∉ [Reg.core,.width,.table,.word,.bound,.size] := by
    decide
  exact ⟨hs.core,hs.width,hs.table,hs.word,hs.size,fun x hx => hs.empty _ (h x hx)⟩

omit [DecidableEq K] in
theorem Ready.oracle {I : Input} {w : List ℕ} {s : Store K} (hs : Ready r I w s) :
    OracleOk (r .core) (r .C') (r .I') (r .T') (r .Rf) (r .width) (r .Ra) (r .Rs) (r .table)
      (ids (Exec.core I)) I s :=
  ⟨hs.core,hs.empty _ (by decide),hs.empty _ (by decide),hs.empty _ (by decide),
    hs.empty _ (by decide),hs.width,hs.empty _ (by decide),hs.empty _ (by decide),hs.table⟩

/-- A bound on one round with a consumer of cost `ck`. -/
def bodyCost (I : Input) (ck : ℕ) : ℕ :=
  Census.censusCost (Exec.core I).length (ids (Exec.core I)).sum I.n (types (Exec.core I).length) +
    (ck + (I.n + types (Exec.core I).length + 1))

/-- One round of the loop on a core order: the census of the order, the consumer
on it, and the census dropped. -/
def bodyTicks (I : Input) (j a : ℕ) :=
  Census.censusTicks I (tuple I j) + (a + (I.n + types (Exec.core I).length + 1))

theorem body_metered (hr : Function.Injective r) {I : Input} {j : ℕ} (hv : valid I j = true)
    {s : Store K} (hs : Ready r I (tuple I j) s) {k : Flow K} {Acc : K} (hA : ∀ x, r x ≠ Acc)
    {v : List Bool} {a ck : ℕ}
    (hk : Metered k (s[r .census ↦ ulist (roundCensus I j)])
      ((s[r .census ↦ ulist (roundCensus I j)])[Acc ↦ v]) a ck) :
    Metered (body r k) s (s[Acc ↦ v]) (bodyTicks I j a) (bodyCost I ck) := by
  have hA' : ∀ x, Acc ≠ r x := fun x e => hA x e.symm
  have z_census : s (r .census) = [] := hs.empty _ (by decide)
  have c1 := Census.censusFlow_metered (r ∘ cenReg) (hr.comp cenReg_injective) (tuple_lt I j)
    (length_tuple I j) (tuple_nodup hv) hs.census (hs.empty _ (by decide)) z_census
    (hs.empty _ (by decide))
  change Metered _ s (s[r .census ↦ ulist (roundCensus I j)]) _ _ at c1
  have c3 := dropAll_eq (A := r .census) (ulist (roundCensus I j))
    (s := (s[r .census ↦ ulist (roundCensus I j)])[Acc ↦ v]) (by simp [hA])
  rw [length_ulist,sum_roundCensus,length_roundCensus] at c3
  refine (c1.seq (hk.seq (Metered.fixed c3))).congr ?_ rfl le_rfl
  · funext x
    chain_at x [r .census,Acc]

theorem body_runs (hr : Function.Injective r) {I : Input} {j : ℕ} (hv : valid I j = true)
    {s : Store K} (hs : Ready r I (tuple I j) s) {k : Flow K} {Acc : K} (hA : ∀ x, r x ≠ Acc)
    {v : List Bool} {ck : ℕ}
    (hk : RunsLE k (s[r .census ↦ ulist (roundCensus I j)])
      ((s[r .census ↦ ulist (roundCensus I j)])[Acc ↦ v]) ck) :
    RunsLE (body r k) s (s[Acc ↦ v]) (bodyCost I ck) := by
  obtain ⟨a, le, run⟩ := hk
  exact (body_metered hr hv hs hA (k := k) (v := v) (a := a) (ck := ck) ⟨run,le⟩).bounded

/-- The bound of the order sweep over a core of length `h` and label sum `S`, on
`n` labels, with a body of cost `cp`. -/
def sweepCost (h S n cp : ℕ) : ℕ :=
  h^h*((h*(5*h+12+h*(10*h+(2*(2*(h*(2*S+3+1)+h+2)+(2*S+3)) + (5*n*n+3*n+4) + 1)+19))+1+
    (h*(2*h+4)+1)+(cp+2+2*h*h))+h*(2*h+6)+5)+1

/-- The stores used by both the upper bound and the comparison of
durations. The word wraps even when the sole tuple is empty. -/
theorem stage_invariants (hr : Function.Injective r) {I : Input} {s : Store K}
    (hs : Ready r I (tuple I 0) s) {Acc : K} (hA : ∀ x, r x ≠ Acc)
    (f : ℕ → List Bool → List Bool) :
    (∀ j, Ready r I (if j < rounds I then tuple I j else tuple I 0) (stage r I s Acc f j)) ∧
    (∀ j < rounds I, Ready r I (tuple I j) (stage r I s Acc f j)) ∧
    (∀ j, stage r I s Acc f j Acc = acc I f (s Acc) j) ∧
    (∀ j, (stage r I s Acc f (j+1))[r .word ↦ stage r I s Acc f j (r .word)] =
      (stage r I s Acc f j)[Acc ↦ acc I f (s Acc) (j+1)]) ∧
    stage r I s Acc f 0 = s ∧
    stage r I s Acc f (rounds I) = s[Acc ↦ acc I f (s Acc) (rounds I)] := by
  have hA' : ∀ x, Acc ≠ r x := fun x e => hA x e.symm
  have hG : ∀ j, Ready r I (if j < rounds I then tuple I j else tuple I 0)
      (stage r I s Acc f j) := fun j => (hs.word_update hr _).other hA _
  have hG' : ∀ j < rounds I, Ready r I (tuple I j) (stage r I s Acc f j) := by
    intro j hj
    have := hG j
    rwa [ite_eq_left hj] at this
  have hGA : ∀ j, stage r I s Acc f j Acc = acc I f (s Acc) j := fun j => by simp [stage]
  have hstep : ∀ j, (stage r I s Acc f (j+1))[r .word ↦ stage r I s Acc f j (r .word)] =
      (stage r I s Acc f j)[Acc ↦ acc I f (s Acc) (j+1)] := by
    intro j
    funext x
    simp only [stage]
    chain_at x [r .word,Acc]
  have h0 : stage r I s Acc f 0 = s := by
    funext x
    simp only [stage,ite_eq_left (rounds_pos I),acc,← hs.word]
    chain_at x [r .word,Acc]
  have hN : stage r I s Acc f (rounds I) = s[Acc ↦ acc I f (s Acc) (rounds I)] := by
    funext x
    simp only [stage,ite_eq_right (lt_irrefl (rounds I)),← hs.word]
    chain_at x [r .word,Acc]
  exact ⟨hG, hG', hGA, hstep, h0, hN⟩

/-- The order loop folds the consumer over the core orders. Started on a ready
store with the tuple at its start, it ends with the consumer's stack after
every round and every other stack restored. In round `j` on a core order the
consumer `k` finds the census of the order on `census`, and turns its stack
`Acc` into `f j` of itself. -/
theorem loop_runs (hr : Function.Injective r) {I : Input} {s : Store K}
    (hs : Ready r I (tuple I 0) s) {k : Flow K} {Acc : K} (hA : ∀ x, r x ≠ Acc)
    (f : ℕ → List Bool → List Bool) {ck : ℕ}
    (hk : ∀ j < rounds I, valid I j = true →
      RunsLE k ((stage r I s Acc f j)[r .census ↦ ulist (roundCensus I j)])
        (((stage r I s Acc f j)[r .census ↦ ulist (roundCensus I j)])
          [Acc ↦ f j (acc I f (s Acc) j)]) ck) :
    RunsLE (loopFlow r k) s (s[Acc ↦ acc I f (s Acc) (rounds I)])
      (sweepCost (Exec.core I).length (ids (Exec.core I)).sum I.n (bodyCost I ck)) := by
  obtain ⟨hG, hG', hGA, hstep, h0, hN⟩ := stage_invariants hr hs hA f
  have hs1 : [r .word,r .E,r .bound,r .T,r .F,r .P,r .P',r .X,r .Y,r .X',r .Y',r .R,
      r .Bad].Nodup :=
    List.Nodup.map hr (by decide : [Reg.word,.E,.bound,.T,.F,.P,.P',.X,.Y,.X',.Y',.R,
      .Bad].Nodup)
  have hq : [r .core,r .X,r .Y,r .C',r .I',r .T',r .Rf,r .width,r .Ra,r .Rs,r .table,
      r .R].Nodup :=
    List.Nodup.map hr (by decide : [Reg.core,.X,.Y,.C',.I',.T',.Rf,.width,.Ra,.Rs,.table,
      .R].Nodup)
  have hd : ∀ A ∈ [r .word,r .P,r .P',r .X,r .Y,r .T,r .X',r .Y',r .R,r .Bad],
      A ∉ [r .core,r .C',r .I',r .T',r .Rf,r .width,r .Ra,r .Rs,r .table] :=
    map_disjoint hr (l := [.word,.P,.P',.X,.Y,.T,.X',.Y',.R,.Bad])
      (m := [.core,.C',.I',.T',.Rf,.width,.Ra,.Rs,.table]) (by decide)
  have c := coreSweep_runs hs1 hq hd I (p := body r k) (cp := bodyCost I ck)
    (stage r I s Acc f)
    (fun j hj => by rw [(hG j).word,ite_eq_left (show j < rounds I from hj)]; rfl)
    (by
      rw [(hG _).word,ite_eq_right (show ¬ (Exec.core I).length^(Exec.core I).length < rounds I
        from lt_irrefl _),tuple,Nat.sub_zero]
      rfl)
    (fun j _ => (hG j).empty _ (by decide)) (fun j _ => (hG j).bound)
    (fun j _ => (hG j).empty _ (by decide)) (fun j _ => (hG j).empty _ (by decide))
    (fun j _ => (hG j).empty _ (by decide)) (fun j _ => (hG j).empty _ (by decide))
    (fun j _ => (hG j).empty _ (by decide)) (fun j _ => (hG j).empty _ (by decide))
    (fun j _ => (hG j).empty _ (by decide)) (fun j _ => (hG j).empty _ (by decide))
    (fun j _ => (hG j).empty _ (by decide)) (fun j _ => (hG j).oracle)
    (fun j hj hv => by
      have hv' : valid I j = true := (valid_iff I j).mpr hv
      rw [hstep,acc,ite_eq_left hv',← hGA j]
      exact body_runs hr hv' (hG' j hj) hA (by rw [hGA j]; exact hk j hj hv'))
    (fun j _ hv => by
      have hv' : valid I j = false := by
        rw [← Bool.not_eq_true,valid_iff]
        exact hv
      rw [hstep,acc,ite_eq_right (by simp [hv']),← hGA j]
      exact Function.update_eq_self Acc _)
  exact c.congr h0 hN le_rfl

/-! ### From the encoded input -/

variable (r)

/-- The encoded input on the loop's stacks: the number of labels and the table,
with every other stack of the loop empty. -/
structure Encoded (I : Input) (s : Store K) : Prop where
  width : s (r .width) = unary I.n
  table : s (r .table) = comparisonBits I
  empty : ∀ x, x ∉ [Reg.width,.table] → s (r x) = []

/-- The store after the greedy cover and the setup of the sweep. -/
def start (I : Input) (s : Store K) : Store K :=
  s[r .core ↦ ulist (ids (Exec.core I))][r .word ↦ ulist (tuple I 0)]
    [r .bound ↦ unary ((Exec.core I).length-1)][r .size ↦ unary (Exec.core I).length]

/-- The greedy cover, the setup, the loop with consumer `k`, and the cleanup of
the core list, the tuple, the digit bound and the length of the core. -/
def ordersFlow (k : Flow K) : Flow K :=
  .seq (frontFlow r) (.seq (loopFlow r k) (.seq (dropAll (r .core)) (.seq (dropAll (r .word))
    (.seq (dropAll (r .bound)) (dropAll (r .size))))))

variable {r}

theorem Encoded.ready (hr : Function.Injective r) {I : Input} {s : Store K}
    (hs : Encoded r I s) : Ready r I (tuple I 0) (start r I s) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  refine ⟨?_,?_,?_,?_,?_,?_,fun x hx => ?_⟩ <;> simp only [start]
  · simp [hr']
  · simp [hr',hs.width]
  · simp [hr',hs.table]
  · simp [hr']
  · simp [hr']
  · simp
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hx
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hx
    have := hs.empty x (by simp [h2,h3])
    simp [hr',h1,h4,h5,h6,this]

/-- The greedy cover and the setup of the sweep, from the encoded input. -/
def frontTicks (I : Input) :=
  Cover.coverTicks I + setupTicks (ids (Exec.core I)).sum (Exec.core I).length

theorem front_metered (hr : Function.Injective r) {I : Input} {s : Store K} (hs : Encoded r I s) :
    Metered (frontFlow r) s (start r I s) (frontTicks I)
      (Cover.coverCost I.n + setupCost (ids (Exec.core I)).sum (Exec.core I).length) := by
  have h : ∀ x ∈ Cover.scratch, coverReg x ∉ [Reg.width,.table] := by decide
  have hc : Cover.Ready (r ∘ coverReg) I s :=
    ⟨hs.width,hs.table,fun x hx => hs.empty _ (h x hx)⟩
  have c := coverSetup_metered (hr.comp coverReg_injective) hc (hs.empty _ (by decide))
    (hs.empty _ (by decide)) (hs.empty _ (by decide)) (hs.empty _ (by decide))
    (hs.empty _ (by decide)) (hs.empty _ (by decide)) (D := r .word) (B := r .bound)
    (H := r .size) (H' := r .size')
    (List.Nodup.map hr (by decide : [Reg.core,.cover .counts',.word,.bound,.size,.size',
      .cover .temp].Nodup))
    (hs.empty _ (by decide)) (hs.empty _ (by decide)) (hs.empty _ (by decide))
    (hs.empty _ (by decide))
  rw [← tuple_zero] at c
  exact c

theorem front_runs (hr : Function.Injective r) {I : Input} {s : Store K} (hs : Encoded r I s) :
    RunsLE (frontFlow r) s (start r I s)
      (Cover.coverCost I.n + setupCost (ids (Exec.core I)).sum (Exec.core I).length) :=
  (front_metered hr hs).bounded

/-- A bound on the greedy cover, the setup, the loop with a consumer of cost
`ck`, and the cleanup. -/
def ordersCost (I : Input) (ck : ℕ) : ℕ :=
  Cover.coverCost I.n + setupCost (ids (Exec.core I)).sum (Exec.core I).length +
    sweepCost (Exec.core I).length (ids (Exec.core I)).sum I.n (bodyCost I ck) +
    ((ids (Exec.core I)).sum + (Exec.core I).length*(Exec.core I).length +
      3*(Exec.core I).length + 4)

/-- The four final drains use the restored tuple and the actual digit bound. -/
def closeTicks (I : Input) :=
  let h := (Exec.core I).length
  (ids (Exec.core I)).sum + h + h*h + (h-1) + h + 4

theorem orders_close (hr : Function.Injective r) {I : Input} {s : Store K} (hs : Encoded r I s)
    {k : Flow K} {Acc : K} (hA : ∀ x, r x ≠ Acc) {a : List Bool} {time : ℕ}
    (inside : Runs (loopFlow r k) (start r I s) ((start r I s)[Acc ↦ a]) time) :
    Runs (ordersFlow r k) s (s[Acc ↦ a]) (frontTicks I + (time + closeTicks I)) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have hA' : ∀ x, Acc ≠ r x := fun x e => hA x e.symm
  have z1 : s (r .core) = [] := hs.empty _ (by decide)
  have z2 : s (r .word) = [] := hs.empty _ (by decide)
  have z3 : s (r .bound) = [] := hs.empty _ (by decide)
  have z4 : s (r .size) = [] := hs.empty _ (by decide)
  set t := (start r I s)[Acc ↦ a]
  have d1 := dropAll_eq (A := r .core) (ulist (ids (Exec.core I))) (s := t)
    (by simp [t,start,hr',hA])
  have d2 := dropAll_eq (A := r .word) (ulist (tuple I 0)) (s := t[r .core ↦ []])
    (by simp [t,start,hr',hA])
  have d3 := dropAll_eq (A := r .bound) (unary ((Exec.core I).length-1))
    (s := t[r .core ↦ []][r .word ↦ []]) (by simp [t,start,hr',hA])
  have d4 := dropAll_eq (A := r .size) (unary (Exec.core I).length)
    (s := t[r .core ↦ []][r .word ↦ []][r .bound ↦ []]) (by simp [t,start,hr',hA])
  refine ((front_metered hr hs).run.seq (inside.seq (d1.seq (d2.seq (d3.seq d4))))).congr ?_ ?_
  · funext x
    simp only [t,start]
    chain_at x [r .size,r .bound,r .word,r .core,Acc]
  · have hw : (ulist (tuple I 0)).length = (Exec.core I).length*(Exec.core I).length := by
      rw [length_ulist,tuple_zero,List.sum_replicate,List.length_replicate,smul_eq_mul]
      rcases Nat.eq_zero_or_pos (Exec.core I).length with h | h
      · simp [h]
      · rw [Nat.mul_sub_one]
        have := Nat.le_mul_self (Exec.core I).length
        omega
    rw [length_ulist,hw,length_unary,length_unary]
    have hl : (ids (Exec.core I)).length = (Exec.core I).length := List.length_map ..
    rw [hl]
    simp only [closeTicks]
    omega

/-- The order stage of the evaluator. From the encoded input it folds the
consumer over the core orders and changes no other stack. In round `j` on a
core order the consumer `k` finds the census of the order on `census`, and
turns its stack `Acc` into `f j` of itself. -/
theorem orders_runs (hr : Function.Injective r) {I : Input} {s : Store K} (hs : Encoded r I s)
    {k : Flow K} {Acc : K} (hA : ∀ x, r x ≠ Acc) (f : ℕ → List Bool → List Bool) {ck : ℕ}
    (hk : ∀ j < rounds I, valid I j = true →
      RunsLE k ((stage r I (start r I s) Acc f j)[r .census ↦ ulist (roundCensus I j)])
        (((stage r I (start r I s) Acc f j)[r .census ↦ ulist (roundCensus I j)])
          [Acc ↦ f j (acc I f (s Acc) j)]) ck) :
    RunsLE (ordersFlow r k) s (s[Acc ↦ acc I f (s Acc) (rounds I)]) (ordersCost I ck) := by
  have hA' : ∀ x, Acc ≠ r x := fun x e => hA x e.symm
  have e : start r I s Acc = s Acc := by simp [start,hA']
  have pre := (front_metered hr hs).bound
  have c2 := loop_runs hr (hs.ready hr) hA f (by rw [e]; exact hk)
  rw [e] at c2
  obtain ⟨time, bound, run⟩ := c2
  refine (orders_close hr hs hA run).le ?_
  simp only [ordersCost,closeTicks]
  omega

/-- The order stage computes the evaluator's total when its consumer adds the
evaluator's term of each core order to an encoded value, started at zero. -/
theorem orders_total (hr : Function.Injective r) {I : Input} {s : Store K}
    (hs : Encoded r I s) {k : Flow K} {Acc : K} (hA : ∀ x, r x ≠ Acc) (enc : ℚ → List Bool)
    (h0 : s Acc = enc 0) {f : ℕ → List Bool → List Bool}
    (hf : ∀ j x, f j (enc x) = enc (x + Exec.fixed (pick (Exec.core I) (tuple I j)))) {ck : ℕ}
    (hk : ∀ j < rounds I, valid I j = true →
      RunsLE k ((stage r I (start r I s) Acc f j)[r .census ↦ ulist (roundCensus I j)])
        (((stage r I (start r I s) Acc f j)[r .census ↦ ulist (roundCensus I j)])
          [Acc ↦ f j (acc I f (s Acc) j)]) ck) :
    RunsLE (ordersFlow r k) s (s[Acc ↦ enc (Exec.total I)]) (ordersCost I ck) := by
  have c := orders_runs hr hs hA f hk
  rwa [h0,acc_total I enc hf] at c

end Flows

end HasseCounting.Stack.Loop
