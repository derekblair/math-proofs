import HasseController

/-! Stages of the consumer of the order stage. A stage computes, in a round on a core
order, a natural value of that order as a word on its own stack, at a bit length that
its width flow lays down from the number of labels. The term of a core order is the
product of its interpolation value, the number of its tuples of type words, and the
factorials of its census. So the term stage of an interpolation stage is the
interpolation stage followed by the factorial flow, which already runs on stacks. The
interpolation stage itself is the remaining obligation: the grid stage, the point
evaluation with its array solves, and the Lagrange sum. -/
namespace HasseCounting.Stack.Cons

open HasseVertexCoverFPT Odometer Arith Routines Loop Ctrl
open CoMoMRecursiveEvaluator CoMoMGenericMinors CoMoMCoefficientGrowth GapTupleCoefficients

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-! ### The interpolation value of a core order -/

section Value

variable {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V] [DecidableLT V]

/-- The interpolation value of a core order as a natural number: the number of tuples
of type words of the order, each type occurring as often as in the order's census. -/
noncomputable def interpNat (c : List V) : ℕ :=
  tupleCount (Exec.accept c) ((Finset.univ : Finset (Slot c)).toList) (census (Exec.kind c))

/-- It is the value the evaluator interpolates on the grid. -/
theorem interpNat_eq (c : List V) :
    (interpNat c : ℚ) =
      Exec.recover (HasseCounting.matrix (Exec.accept c))
        (integerMatrix (fun i : Slot c => i.val) (Exec.exponent (types c.length)))
        (Fintype.card V) (fun t => ((census (Exec.kind c) t : ℕ) : ℤ)) := by
  have h := Exec.recover_exact (Exec.accept c) (census (Exec.kind c)) (fun i : Slot c => i.val)
    (Exec.exponent (types c.length)) (fun _ _ h => Fin.ext h)
    (fun _ _ h => (Exec.number _).injective (Fin.ext h)) ((Finset.univ : Finset (Slot c)).toList)
    (Finset.nodup_toList _) (by simp)
  have p : (fun t => ((census (Exec.kind c) t : ℕ) : ℤ)) =
      (signed (census (Exec.kind c))) := by
    funext t
    simp [signed]
  rw [census_mass (Exec.kind c)] at h
  rw [← p] at h
  exact h.symm

/-- The term of a core order is its interpolation value times the factorials of its
census: every board is a tuple of type words with its rows labeled. -/
theorem fixedNat_interpNat (c : List V) :
    fixedNat c = interpNat c * ∏ t, (census (Exec.kind c) t).factorial :=
  board_count (a := Exec.accept c) (kind := Exec.kind c)
    ((Finset.univ : Finset (Slot c)).toList) (Finset.nodup_toList _) (by simp)

theorem tally_census (c : List V) (t : Alphabet (types c.length)) :
    Exec.tally c t = census (Exec.kind c) t := (census_apply _ _).symm

/-- The term as an integer: the interpolation value times the product of the factorials
of the tally, which is the factorial flow's factor of the order's census. -/
theorem fixedNat_int (c : List V) :
    ((fixedNat c : ℤ)) = ((interpNat c : ℤ)) * ∏ t, ((Exec.tally c t).factorial : ℤ) := by
  rw [fixedNat_interpNat c]
  push_cast
  congr 1

end Value

/-! ### The count in a word -/

/-- The count is below `2^(n²+1)`: it is at most `n!`, which is at most `n^n`, which is
at most `2^(n·n)`. -/
theorem count_lt_two_pow (I : Input) : count I < 2 ^ (I.n * I.n + 1) := by
  have h1 := count_at_most_factorial I
  have h2 : I.n.factorial ≤ I.n ^ I.n := Nat.factorial_le_pow I.n
  have h3 : I.n ^ I.n ≤ 2 ^ (I.n * I.n) := by
    calc I.n ^ I.n ≤ (2 ^ I.n) ^ I.n := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := I.n)).le I.n
      _ = 2 ^ (I.n * I.n) := by rw [pow_mul]
  have h4 : 1 ≤ 2 ^ (I.n * I.n) := Nat.one_le_two_pow
  rw [pow_succ]
  omega

/-! ### Adding a word to another -/

variable {K : Type} [DecidableEq K]

/-- Add the word on `X` to the word on `C`. Both words are consumed and `C` then holds
the word of the sum. -/
def addToFlow (u : Arith.Wiring K) (X C T : K) : Flow K :=
  .seq (moveWord C u.lhs T) (.seq (moveWord X u.rhs T) (.seq (addFlow u) (moveWord u.out C T)))

theorem addToFlow_runs (u : Arith.Wiring K) {X C T : K} (h : (X :: C :: T :: u.list).Nodup)
    (w : ℕ) (c x : ℤ) {s : Store K} (hC : s C = enc w c) (hX : s X = enc w x) (hu : u.Clear s)
    (hT : s T = []) :
    Runs (addToFlow u X C T) s (s[X ↦ []][C ↦ enc w (c+x)]) (8*w+8) := by
  have hl : s u.lhs = [] := hu _ (by simp [Wiring.list])
  have hr : s u.rhs = [] := hu _ (by simp [Wiring.list])
  have ho : s u.out = [] := hu _ (by simp [Wiring.list])
  have hsv : s u.saved = [] := hu _ (by simp [Wiring.list])
  have hu' : u.list.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp h).2).2).2
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  have c1 := moveWord_runs (A := C) (B := u.lhs) (T := T) (by nodup_intro) (enc w c) hC hT
  have c2 := moveWord_runs (A := X) (B := u.rhs) (T := T) (by nodup_intro) (enc w x)
    (s := s[C ↦ []][u.lhs ↦ enc w c ++ s u.lhs]) (by simp [*]) (by simp [*])
  have c3 := addFlow_runs u hu' w c x
    (s := (s[C ↦ []][u.lhs ↦ enc w c ++ s u.lhs])[X ↦ []]
      [u.rhs ↦ enc w x ++ (s[C ↦ []][u.lhs ↦ enc w c ++ s u.lhs]) u.rhs])
    (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*])
  have c4 := moveWord_runs (A := u.out) (B := C) (T := T) (by nodup_intro) (enc w (c+x))
    (s := ((s[C ↦ []][u.lhs ↦ enc w c ++ s u.lhs])[X ↦ []]
      [u.rhs ↦ enc w x ++ (s[C ↦ []][u.lhs ↦ enc w c ++ s u.lhs]) u.rhs])
        [u.lhs ↦ []][u.rhs ↦ []][u.out ↦ enc w (c+x)]) (by simp) (by simp [*])
  refine (c1.seq (c2.seq (c3.seq c4))).congr ?_ ?_
  · funext k
    chain_at k [C,X,u.lhs,u.rhs,u.out,T]
  · simp [*,enc_length]
    omega

/-! ### The store of a round -/

/-- The stacks of the order stage as in round `j` of the sweep over the core of `I`:
the core list, the tuple, the digit bound and the length of the core, the number of
labels and the table. The bit length `w` lies on `Wd`, and every other stack is as in
`b`. -/
def base (r : Loop.Reg → K) (I : Input) (j : ℕ) (Wd : K) (w : ℕ) (b : Store K) : Store K :=
  ((((((b[r .core ↦ ulist (ids (Exec.core I))])[r .word ↦ ulist (Loop.tuple I j)])
    [r .bound ↦ unary ((Exec.core I).length-1)])[r .size ↦ unary (Exec.core I).length])
    [r .width ↦ unary I.n])[r .table ↦ comparisonBits I])[Wd ↦ unary w]

theorem base_other (r : Loop.Reg → K) (I : Input) (j : ℕ) (Wd : K) (w : ℕ) (b : Store K)
    {A : K} (hA : ∀ x, r x ≠ A) (hW : A ≠ Wd) : base r I j Wd w b A = b A := by
  simp only [base]
  rw [Function.update_of_ne hW, Function.update_of_ne (Ne.symm (hA .table)),
    Function.update_of_ne (Ne.symm (hA .width)), Function.update_of_ne (Ne.symm (hA .size)),
    Function.update_of_ne (Ne.symm (hA .bound)), Function.update_of_ne (Ne.symm (hA .word)),
    Function.update_of_ne (Ne.symm (hA .core))]

theorem base_update_apply (hr : Function.Injective r) (I : Input) (j : ℕ) (Wd A : K) (w : ℕ)
    (b : Store K) (v : List Bool) (hWd : ∀ x, r x ≠ Wd) {k : K} (hk : k ≠ A) :
    base r I j Wd w (b[A ↦ v]) k = base r I j Wd w b k := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  simp only [base]
  chain_at k [r .core, r .word, r .bound, r .size, r .width, r .table, Wd]

theorem base_update (hr : Function.Injective r) (I : Input) (j : ℕ) (Wd A : K) (w : ℕ)
    (b : Store K) (v : List Bool) (hA : ∀ x, r x ≠ A) (hWd : ∀ x, r x ≠ Wd) (hAW : A ≠ Wd) :
    base r I j Wd w (b[A ↦ v]) = (base r I j Wd w b)[A ↦ v] := by
  funext k
  by_cases hk : k = A
  · rw [hk, Function.update_self, base_other r I j Wd w (b[A ↦ v]) hA hAW, Function.update_self]
  · rw [Function.update_of_ne hk]
    exact base_update_apply hr I j Wd A w b v hWd hk

theorem base_census (r : Loop.Reg → K) (I : Input) (j : ℕ) (Wd Out : K) (w : ℕ) (b : Store K)
    (C v : List Bool) (h : Out ≠ r .census) :
    ((base r I j Wd w b)[r .census ↦ C])[Out ↦ v] (r .census) = C := by
  simp [Function.update_of_ne (Ne.symm h)]

theorem base_out (r : Loop.Reg → K) (I : Input) (j : ℕ) (Wd Out : K) (w : ℕ) (b : Store K)
    (C v : List Bool) :
    ((base r I j Wd w b)[r .census ↦ C])[Out ↦ v] Out = v := by
  simp

theorem base_wd (r : Loop.Reg → K) (I : Input) (j : ℕ) (Wd Out : K) (w : ℕ) (b : Store K)
    (C v : List Bool) (h1 : Wd ≠ Out) (h2 : Wd ≠ r .census) :
    ((base r I j Wd w b)[r .census ↦ C])[Out ↦ v] Wd = unary w := by
  simp only [Function.update_of_ne h1, Function.update_of_ne h2]
  simp [base]

/-- The store of a round as a stage sees it: `base`, with the census of the round's core
order on the census stack. -/
def staged (r : Loop.Reg → K) (I : Input) (j : ℕ) (Wd : K) (w : ℕ) (b : Store K) : Store K :=
  (base r I j Wd w b)[r .census ↦ ulist (Loop.roundCensus I j)]

/-! ### Stages -/

/-- The flows of a stage and their bounds, without the run statements. -/
structure StageData (K : Type) : Type 1 where
  /-- The bit length of the stage's words, from the number of labels. -/
  width : ℕ → ℕ
  /-- The bit length in unary on `Wd`, from the number of labels in unary. -/
  widthFlow : Flow K
  /-- The value of the round's core order as a word on `Out`. -/
  flow : Flow K
  /-- A bound on the transitions of the width flow. -/
  widthCost : ℕ → ℕ
  /-- A bound on the transitions of a round. -/
  cost : Input → ℕ
  /-- The stacks the flows use besides `Wd`, `Out` and those of `base`. They are empty
  when a flow starts. -/
  scratch : List K

/-- A stage of the consumer computes a natural value `val I j` of the core order of
round `j` as a word on `Out`. Its flows and bounds are those of `StageData`; the
remaining fields are its run statements. Its words have `width I.n` bits, and `widthFlow` lays
that number down in unary on `Wd` from the number of labels. In a round, `flow` starts
from a store whose loop stacks hold their round contents, with the bit length on `Wd`,
with the census of the order on the census stack, and with `Out` and the scratch stacks
empty. It leaves the word of the value on `Out` and changes no other stack. -/
structure Stage (K : Type) [DecidableEq K] (r : Loop.Reg → K) (Wd Out : K)
    (val : Input → ℕ → ℕ) : Type 1 where
  /-- The bit length of the stage's words, from the number of labels. -/
  width : ℕ → ℕ
  /-- The bit length in unary on `Wd`, from the number of labels in unary. -/
  widthFlow : Flow K
  /-- The value of the round's core order as a word on `Out`. -/
  flow : Flow K
  /-- A bound on the transitions of the width flow. -/
  widthCost : ℕ → ℕ
  /-- A bound on the transitions of a round. -/
  cost : Input → ℕ
  /-- The stacks the flows use besides `Wd`, `Out` and those of `base`. They are empty
  when a flow starts. -/
  scratch : List K
  nodup : (Wd :: Out :: scratch).Nodup
  ne_r : ∀ A ∈ Wd :: Out :: scratch, ∀ x, r x ≠ A
  /-- A word has at least one bit. -/
  width_pos : ∀ n, 1 ≤ width n
  /-- The count fits in a word. -/
  count_lt : ∀ I : Input, count I < 2 ^ (width I.n)
  width_runs : ∀ (n : ℕ) {s : Store K}, s (r .width) = unary n → s Wd = [] →
      (∀ A ∈ scratch, s A = []) →
      RunsLE widthFlow s (s[Wd ↦ unary (width n)]) (widthCost n)
  runs : ∀ (I : Input) (j : ℕ), j < Loop.rounds I → Loop.valid I j = true →
      ∀ (b : Store K), (∀ A ∈ scratch, b A = []) → b Out = [] →
      RunsLE flow (staged r I j Wd (width I.n) b)
        ((staged r I j Wd (width I.n) b)[Out ↦ enc (width I.n) (val I j)]) (cost I)

/-- The flows and bounds of a stage. -/
def Stage.toStageData (K : Type) [DecidableEq K] {r : Loop.Reg → K} {Wd Out : K}
    {val : Input → ℕ → ℕ} (t : Stage K r Wd Out val) : StageData K :=
  ⟨t.width, t.widthFlow, t.flow, t.widthCost, t.cost, t.scratch⟩

/-- The stage of the term of a core order. -/
abbrev Term (K : Type) [DecidableEq K] (r : Loop.Reg → K) (Wd Out : K) : Type 1 :=
  Stage K r Wd Out (fun I j => fixedNat (pick (Exec.core I) (Loop.tuple I j)))

/-- The stage of the interpolation value of a core order. -/
abbrev Interp (K : Type) [DecidableEq K] (r : Loop.Reg → K) (Wd Out : K) : Type 1 :=
  Stage K r Wd Out (fun I j => interpNat (pick (Exec.core I) (Loop.tuple I j)))

/-! ### The term stage of an interpolation stage -/

theorem mulCost_eq (w : ℕ) : mulCost w = 2*w*w + 7*w + 5 := by
  unfold mulCost Mul.ticks
  ring

/-- The factorial flow at a bit length `w`: the width stack holds `unary w` and the
words have `w` bits. -/
theorem factorials_bits (u : Arith.Wiring K) {A X W W' N N' One C P T T' : K}
    (h : (A :: X :: W :: W' :: N :: N' :: One :: C :: P :: T :: T' :: u.list).Nodup)
    {w : ℕ} (hw : 1 ≤ w) (l : List ℕ) (p : ℤ) {s : Store K} (hA : s A = ulist l)
    (hX : s X = []) (hWd : s W = unary w) (hW' : s W' = []) (hN : s N = [])
    (hN' : s N' = []) (hOne : s One = []) (hC : s C = []) (hP : s P = enc w p)
    (hu : u.Clear s) (hT : s T = []) (hT' : s T' = []) :
    Runs (factorialsFlow u A X W W' N N' One C P T T') s (s[P ↦ enc w (p * factProd l)])
      (factorialsCost (w-1) l) := by
  have r := factorialsFlow_runs u h (w-1) l p hA hX (by rw [Nat.sub_add_cancel hw]; exact hWd)
    hW' hN hN' hOne hC (by rw [Nat.sub_add_cancel hw]; exact hP) hu hT hT'
  rw [Nat.sub_add_cancel hw] at r
  exact r

/-- The bound on the factorial flow at the bit length `w`. -/
theorem factorialsCost_bits_le {w : ℕ} (hw : 1 ≤ w) (l : List ℕ) :
    factorialsCost (w-1) l ≤ (l.sum + l.length + 1) * (16 * w + 23 + mulCost w) := by
  have h := factorialsCost_le (w-1) l
  rw [Nat.sub_add_cancel hw] at h
  exact h

/-- The flow of the term stage of an interpolation stage: the interpolation value, then
the factorial factor of the order's census. The unit and the factorial flow's stacks
are among the interpolation stage's scratch stacks. -/
def termFlow (r : Loop.Reg → K) (Wd Out : K) (d : StageData K) (u : Arith.Wiring K)
    (X W2 N N' One Cn T T' : K) : Flow K :=
  .seq d.flow (factorialsFlow u (r .census) X Wd W2 N N' One Cn Out T T')

/-- The bound on a round of the term stage: the interpolation stage and the factorial
factor, for a census of `n` labels on `types` types. -/
def termCost (d : StageData K) (I : Input) : ℕ :=
  d.cost I + (I.n + types (Exec.core I).length + 1) * (16 * d.width I.n + 23 + mulCost (d.width I.n))

theorem termFlow_runs (i : Interp K r Wd Out) (u : Arith.Wiring K) (X W2 N N' One Cn T T' : K)
    (hnd : (r .census :: X :: Wd :: W2 :: N :: N' :: One :: Cn :: Out :: T :: T' :: u.list).Nodup)
    (hsub : ∀ A ∈ X :: W2 :: N :: N' :: One :: Cn :: T :: T' :: u.list, A ∈ i.scratch)
    (I : Input) (j : ℕ) (hj : j < Loop.rounds I) (hv : Loop.valid I j = true) (b : Store K)
    (hb : ∀ A ∈ i.scratch, b A = []) (hOut : b Out = []) :
    RunsLE (termFlow r Wd Out i.toStageData u X W2 N N' One Cn T T')
      (staged r I j Wd (i.width I.n) b)
      ((staged r I j Wd (i.width I.n) b)
        [Out ↦ enc (i.width I.n) (fixedNat (pick (Exec.core I) (Loop.tuple I j)))])
      (termCost i.toStageData I) := by
  have hnd' := hnd
  nodup_ne hnd'
  have hO : Out ∉ i.scratch := (List.nodup_cons.mp (List.nodup_cons.mp i.nodup).2).1
  have hem : ∀ A ∈ X :: W2 :: N :: N' :: One :: Cn :: T :: T' :: u.list,
      ((staged r I j Wd (i.width I.n) b)
        [Out ↦ enc (i.width I.n) (interpNat (pick (Exec.core I) (Loop.tuple I j)))]) A = [] := by
    intro A hA
    have hA' : A ∈ i.scratch := hsub A hA
    have hne : ∀ x, r x ≠ A := i.ne_r A (by simp [hA'])
    have hO' : A ≠ Out := fun e => hO (e ▸ hA')
    have hW' : A ≠ Wd := fun e =>
      (List.nodup_cons.mp i.nodup).1 (List.mem_cons_of_mem _ (e ▸ hA'))
    simp only [staged, Function.update_of_ne hO', Function.update_of_ne (Ne.symm (hne .census))]
    rw [base_other r I j Wd _ b hne hW']
    exact hb A hA'
  have h1 : RunsLE i.flow (staged r I j Wd (i.width I.n) b)
      ((staged r I j Wd (i.width I.n) b)
        [Out ↦ enc (i.width I.n) (interpNat (pick (Exec.core I) (Loop.tuple I j)))]) (i.cost I) :=
    i.runs I j hj hv b hb hOut
  have h2 := factorials_bits u hnd (i.width_pos I.n) (Loop.roundCensus I j)
    (interpNat (pick (Exec.core I) (Loop.tuple I j)))
    (s := (staged r I j Wd (i.width I.n) b)
      [Out ↦ enc (i.width I.n) (interpNat (pick (Exec.core I) (Loop.tuple I j)))])
    (by simp only [staged]; exact base_census r I j Wd Out _ _ _ _ (by assumption))
    (hem _ (by simp))
    (by simp only [staged]; exact base_wd r I j Wd Out _ _ _ _ (by assumption) (by assumption))
    (hem _ (by simp)) (hem _ (by simp)) (hem _ (by simp)) (hem _ (by simp)) (hem _ (by simp))
    (by simp only [staged]; exact base_out r I j Wd Out _ _ _ _)
    (fun A hA => hem A (by simp [hA]))
    (hem _ (by simp)) (hem _ (by simp))
  have term : ((interpNat (pick (Exec.core I) (Loop.tuple I j)) : ℤ) *
      factProd (Loop.roundCensus I j)) =
      (fixedNat (pick (Exec.core I) (Loop.tuple I j)) : ℤ) := by
    rw [Term.factProd_round I j, fixedNat_int]
  have cost : factorialsCost (i.width I.n - 1) (Loop.roundCensus I j) ≤
      (I.n + types (Exec.core I).length + 1) * (16 * i.width I.n + 23 + mulCost (i.width I.n)) := by
    have h := factorialsCost_bits_le (i.width_pos I.n) (Loop.roundCensus I j)
    rwa [Loop.sum_roundCensus, Loop.length_roundCensus] at h
  refine (h1.seq (h2.le le_rfl)).congr rfl ?_ ?_
  · rw [Function.update_idem, term]
  · exact Nat.add_le_add_left cost _

/-- Append the census factorials while retaining the concrete flow. -/
noncomputable def makeTerm (i : Interp K r Wd Out) (u : Arith.Wiring K) (X W2 N N' One Cn T T' : K)
    (hnd : (r .census :: X :: Wd :: W2 :: N :: N' :: One :: Cn :: Out :: T :: T' :: u.list).Nodup)
    (hsub : ∀ A ∈ X :: W2 :: N :: N' :: One :: Cn :: T :: T' :: u.list, A ∈ i.scratch) :
    Term K r Wd Out :=
  ⟨i.width, i.widthFlow, termFlow r Wd Out i.toStageData u X W2 N N' One Cn T T', i.widthCost,
    termCost i.toStageData, i.scratch, i.nodup, i.ne_r, i.width_pos, i.count_lt, i.width_runs,
    termFlow_runs i u X W2 N N' One Cn T T' hnd hsub⟩

/-- There is a term stage of an interpolation stage: its flow is the interpolation
stage's flow followed by the factorial factor, and its cost bound adds the factorial
factor's. The other fields are the interpolation stage's. -/
theorem termOf (i : Interp K r Wd Out) (u : Arith.Wiring K) (X W2 N N' One Cn T T' : K)
    (hnd : (r .census :: X :: Wd :: W2 :: N :: N' :: One :: Cn :: Out :: T :: T' :: u.list).Nodup)
    (hsub : ∀ A ∈ X :: W2 :: N :: N' :: One :: Cn :: T :: T' :: u.list, A ∈ i.scratch) :
    ∃ t : Term K r Wd Out, t.width = i.width ∧ t.widthFlow = i.widthFlow ∧
      t.widthCost = i.widthCost ∧ t.scratch = i.scratch ∧
      t.flow = termFlow r Wd Out i.toStageData u X W2 N N' One Cn T T' ∧
      t.cost = termCost i.toStageData :=
  ⟨makeTerm i u X W2 N N' One Cn T T' hnd hsub, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Bounds -/

/-- A power of a number from one is from one. -/
theorem pow_ge_one (X e : ℕ) (hX : 1 ≤ X) : 1 ≤ X ^ e := Nat.one_le_pow e X (by omega)

/-- Multiplying by a larger power. -/
theorem mul_pow_le {c e f X : ℕ} (hX : 0 < X) (h : e ≤ f) : c * X ^ e ≤ c * X ^ f :=
  Nat.mul_le_mul_left c (Nat.pow_le_pow_right hX h)

/-- The factorial factor's transitions for a core of at most `2k` entries, at a bit
length below `F (n+1)^ww`. -/
theorem factor_bound {n h k w F ww : ℕ} (hk : h ≤ 2*k) (hT : types h + 1 ≤ 3*(h+1)^2)
    (hw : w ≤ F * (n+1)^ww) :
    (n + types h + 1) * (16*w + 23 + mulCost w) ≤
      (4 * (2*k+1)^2 * (2*F*F + 23*F + 28)) * (n+1)^(2*ww+1) := by
  have hy : 1 ≤ n+1 := by omega
  have hk1 : h+1 ≤ 2*k+1 := by omega
  have hA : n + types h + 1 ≤ 4 * (2*k+1)^2 * (n+1) := by
    have h1 : n+1 ≤ (2*k+1)^2 * (n+1) := Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos (2*k)))
    have h2 : 3*(2*k+1)^2 ≤ 3*((2*k+1)^2*(n+1)) :=
      Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_right _ (by omega))
    have h3 : types h + 1 ≤ 3*(2*k+1)^2 :=
      hT.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hk1 2))
    calc n + types h + 1 ≤ (n+1) + 3*(2*k+1)^2 := by omega
      _ ≤ (2*k+1)^2*(n+1) + 3*((2*k+1)^2*(n+1)) := Nat.add_le_add h1 h2
      _ = 4 * ((2*k+1)^2*(n+1)) := by ring
      _ = 4 * (2*k+1)^2 * (n+1) := by ring
  have hW2 : w*w ≤ F*F * (n+1)^(2*ww) := by
    calc w*w ≤ (F*(n+1)^ww) * (F*(n+1)^ww) := Nat.mul_le_mul hw hw
      _ = F*F*((n+1)^ww*(n+1)^ww) := by ring
      _ = F*F*(n+1)^(ww+ww) := by rw [pow_add]
      _ = F*F*(n+1)^(2*ww) := by rw [show ww+ww = 2*ww by ring]
  have hB : 16*w + 23 + mulCost w ≤ (2*F*F + 23*F + 28) * (n+1)^(2*ww) := by
    rw [mulCost_eq]
    have e1 : F*(n+1)^ww ≤ F*(n+1)^(2*ww) := mul_pow_le (by omega) (by omega)
    have e2 : 1 ≤ (n+1)^(2*ww) := pow_ge_one _ _ hy
    have s1 : 23*w ≤ 23*(F*(n+1)^(2*ww)) := Nat.mul_le_mul_left 23 (hw.trans e1)
    have s2 : 2*(w*w) ≤ 2*(F*F*(n+1)^(2*ww)) := Nat.mul_le_mul_left 2 hW2
    have s3 : 28 ≤ 28*((n+1)^(2*ww)) := Nat.mul_le_mul_left 28 e2
    calc 16*w + 23 + (2*w*w + 7*w + 5)
        = 23*w + 2*(w*w) + 28 := by ring
      _ ≤ 23*(F*(n+1)^(2*ww)) + 2*(F*F*(n+1)^(2*ww)) + 28*((n+1)^(2*ww)) :=
        Nat.add_le_add (Nat.add_le_add s1 s2) s3
      _ = (2*F*F + 23*F + 28) * (n+1)^(2*ww) := by ring
  calc (n + types h + 1) * (16*w + 23 + mulCost w)
      ≤ (4*(2*k+1)^2*(n+1)) * ((2*F*F + 23*F + 28) * (n+1)^(2*ww)) := Nat.mul_le_mul hA hB
    _ = (4*(2*k+1)^2*(2*F*F + 23*F + 28)) * (n+1)^(2*ww+1) := by
        rw [pow_succ]
        ring

/-- The term stage's cost for a core of at most `2k` entries. -/
theorem termCost_le (i : Interp K r Wd Out) (I : Input) {k : ℕ} (h : hasCoverAtMost I k)
    (tc : ℕ → ℕ) (te wf ww : ℕ)
    (hcost : i.cost I ≤ tc k * ((encodeInput I).length + 1)^te)
    (hwidth : i.width I.n ≤ wf * (I.n+1)^ww) :
    termCost i.toStageData I ≤
      (tc k + (4 * (2*(wf+1)*(wf+1) + 23*(wf+1) + 28)) * (2*k+1)^2) *
        ((encodeInput I).length + 1) ^ max te (max 1 (2*ww)) := by
  have hl : (Exec.core I).length = (chosen I).card := by
    rw [(Exec.core_perm I).length_eq, Finset.length_toList]
  have hh : (Exec.core I).length ≤ 2*k := hl ▸ chosen_le h
  have hT : types (Exec.core I).length + 1 ≤ 3*((Exec.core I).length+1)^2 := types_le _
  have hW : i.width I.n ≤ (wf+1) * (I.n+1)^ww :=
    hwidth.trans (Nat.mul_le_mul_right _ (by omega))
  have hf := factor_bound (n := I.n) (h := (Exec.core I).length)
    (k := k) (w := i.width I.n) (F := wf+1) (ww := ww) hh hT hW
  have hL0 : 0 < (encodeInput I).length + 1 := by omega
  have hE1 := labels_odd_le I ww
  have e1 : tc k * ((encodeInput I).length + 1)^te ≤
      tc k * ((encodeInput I).length + 1) ^ max te (max 1 (2*ww)) :=
    mul_pow_le hL0 (Nat.le_max_left _ _)
  have e2 : (4*(2*k+1)^2*(2*(wf+1)*(wf+1) + 23*(wf+1) + 28)) * (I.n+1)^(2*ww+1) ≤
      (4*(2*k+1)^2*(2*(wf+1)*(wf+1) + 23*(wf+1) + 28)) *
        ((encodeInput I).length + 1) ^ max te (max 1 (2*ww)) :=
    (Nat.mul_le_mul_left _ hE1).trans (mul_pow_le hL0 (Nat.le_max_right te (max 1 (2*ww))))
  simp only [termCost]
  calc i.cost I + (I.n + types (Exec.core I).length + 1) * (16 * i.width I.n + 23 + mulCost (i.width I.n))
      ≤ tc k * ((encodeInput I).length + 1)^te +
        (4*(2*k+1)^2*(2*(wf+1)*(wf+1) + 23*(wf+1) + 28)) * (I.n+1)^(2*ww+1) :=
        Nat.add_le_add hcost hf
    _ ≤ tc k * ((encodeInput I).length + 1) ^ max te (max 1 (2*ww)) +
        (4*(2*k+1)^2*(2*(wf+1)*(wf+1) + 23*(wf+1) + 28)) *
          ((encodeInput I).length + 1) ^ max te (max 1 (2*ww)) := Nat.add_le_add e1 e2
    _ = (tc k + (4 * (2*(wf+1)*(wf+1) + 23*(wf+1) + 28)) * (2*k+1)^2) *
          ((encodeInput I).length + 1) ^ max te (max 1 (2*ww)) := by ring

end HasseCounting.Stack.Cons
