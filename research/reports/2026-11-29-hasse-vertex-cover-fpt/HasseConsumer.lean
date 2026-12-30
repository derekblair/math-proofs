import HasseStage

/-! The consumer of the order stage, built from a term stage. The preparation lays
down the bit length of the stage's words from the number of labels and the accumulator's
word of zero at that length. The body of a round adds the stage's word of the term of
the core order to the accumulator. The cleanup drops the bit length. The consumer's
width holds the count, and its costs are bounded through the stage's own bounds. So a
term stage with bounds of the required shape gives the headline, and so does an
interpolation stage: its term stage appends the factorial factor. -/
namespace HasseCounting.Stack.Cons

open HasseVertexCoverFPT Odometer Arith Routines Loop Ctrl

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

variable {K : Type} [DecidableEq K] {r : Loop.Reg → Port K} {Wd Out : Port K}

/-! ### The ports -/

omit [DecidableEq K] in
theorem start_size (I : Input) : @start K I .size = unary I.n := rfl

omit [DecidableEq K] in
theorem start_source (I : Input) : @start K I .source = comparisonBits I := rfl

omit [DecidableEq K] in
/-- Every port but the size and the source is empty at the start. -/
theorem start_ne (I : Input) {k : Port K} (h1 : k ≠ .size) (h2 : k ≠ .source) :
    start I k = [] := by
  cases k with
  | source => exact absurd rfl h2
  | size => exact absurd rfl h1
  | value => rfl
  | output => rfl
  | work a => rfl

/-! ### The flows of the consumer -/

/-- The preparation: the bit length from the number of labels, then the accumulator's
word of zero at that length. -/
def preOf (d : StageData (Port K)) (Wd W' Acc : Port K) : Flow (Port K) :=
  .seq d.widthFlow (zeroWord Wd W' Acc)

/-- The body of a round on a core order: the stage's word of the round's value, added
to the accumulator word. -/
def roundOf (d : StageData (Port K)) (Out Acc T : Port K) (u : Arith.Wiring (Port K)) :
    Flow (Port K) :=
  .seq d.flow (addToFlow u Out Acc T)

/-- The cleanup: the bit length is dropped. -/
def postOf (Wd : Port K) : Flow (Port K) := dropAll Wd

/-- The store after the preparation: the encoded input, the bit length on `Wd`, and
the word of zero on the accumulator. -/
def readyOf (d : StageData (Port K)) (Wd Acc : Port K) (I : Input) : Store (Port K) :=
  (start I)[Wd ↦ unary (d.width I.n)][Acc ↦ enc (d.width I.n) 0]

/-- A bound on the transitions of the preparation. -/
def preCostOf (d : StageData (Port K)) (I : Input) : ℕ :=
  d.widthCost I.n + 3 * d.width I.n + 2

/-- A bound on the transitions of a round. -/
def roundCostOf (d : StageData (Port K)) (I : Input) : ℕ :=
  d.cost I + 8 * d.width I.n + 8

/-- A bound on the transitions of the cleanup. -/
def postCostOf (d : StageData (Port K)) (I : Input) : ℕ :=
  d.width I.n + 1

theorem preOf_runs (t : Stage (Port K) r Wd Out val) (W' Acc : Port K)
    (hnd : [Wd,W',Acc].Nodup) (I : Input) (hW : (start I) (r .width) = unary I.n)
    (hz : start I Wd = []) (hz' : start I W' = []) (hA : start I Acc = [])
    (hs : ∀ A ∈ t.scratch, start I A = []) :
    RunsLE (preOf t.toStageData Wd W' Acc) (start I) (readyOf t.toStageData Wd Acc I)
      (preCostOf t.toStageData I) := by
  have h1 : RunsLE t.widthFlow (start I) ((start I)[Wd ↦ unary (t.width I.n)]) (t.widthCost I.n) :=
    t.width_runs I.n hW hz hs
  have h2 : Runs (zeroWord Wd W' Acc) ((start I)[Wd ↦ unary (t.width I.n)])
      (((start I)[Wd ↦ unary (t.width I.n)])[Acc ↦ enc (t.width I.n) 0])
      (3 * t.width I.n + 2) := by
    have hnd' := hnd
    nodup_ne hnd'
    have h := zeroWord_runs hnd (t.width I.n) (s := (start I)[Wd ↦ unary (t.width I.n)]) (by simp)
      (by simp [*])
    rw [show (start I)[Wd ↦ unary (t.width I.n)] Acc = [] by simp [*], List.append_nil, ← enc_zero] at h
    exact h
  exact (h1.seq (h2.le le_rfl)).congr rfl rfl le_rfl

theorem readyOf_zero (t : Stage (Port K) r Wd Out val) (Wd Acc : Port K) (I : Input) :
    readyOf t.toStageData Wd Acc I Acc = enc (t.width I.n) 0 := by
  simp [readyOf, Stage.toStageData]

theorem readyOf_encoded (hr : Function.Injective r) (hw : r .width = .size)
    (ht : r .table = .source) (t : Stage (Port K) r Wd Out val)
    {W' Acc : Port K}
    (hne : ∀ A ∈ Wd :: Out :: W' :: Acc :: t.scratch, ∀ y, r y ≠ A)
    (I : Input) : Loop.Encoded r I (readyOf t.toStageData Wd Acc I) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  refine ⟨?_, ?_, ?_⟩
  · show (start I)[Wd ↦ unary (t.width I.n)][Acc ↦ enc (t.width I.n) 0] (r .width) = unary I.n
    rw [Function.update_of_ne (hne Acc (by simp) .width),
      Function.update_of_ne (hne Wd (by simp) .width), hw, start_size]
  · show (start I)[Wd ↦ unary (t.width I.n)][Acc ↦ enc (t.width I.n) 0] (r .table) =
        comparisonBits I
    rw [Function.update_of_ne (hne Acc (by simp) .table),
      Function.update_of_ne (hne Wd (by simp) .table), ht, start_source]
  · intro x hx
    have hx' : x ≠ Loop.Reg.width ∧ x ≠ Loop.Reg.table := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false, not_or] using hx
    show (start I)[Wd ↦ unary (t.width I.n)][Acc ↦ enc (t.width I.n) 0] (r x) = []
    rw [Function.update_of_ne (hne Acc (by simp) x), Function.update_of_ne (hne Wd (by simp) x)]
    exact start_ne I (k := r x) (fun e => hx'.1 (hr.eq_iff.mp (e.trans hw.symm)))
      (fun e => hx'.2 (hr.eq_iff.mp (e.trans ht.symm)))

theorem update_empty_eq {K : Type} [DecidableEq K] (s : Store K) (A : K) (h : s A = []) :
    s[A ↦ []] = s := by
  rw [← h]
  exact Function.update_eq_self A _

theorem postOf_runs (Wd Acc : Port K) (I : Input) (w : ℕ) (h : Wd ≠ Acc)
    (hz : start I Wd = []) (v : List Bool) :
    RunsLE (postOf Wd) ((start I)[Wd ↦ unary w][Acc ↦ enc w 0][Acc ↦ v])
      ((start I)[Acc ↦ v]) (w + 1) := by
  have e1 : ((start I)[Wd ↦ unary w][Acc ↦ enc w 0][Acc ↦ v])[Wd ↦ []] =
      (start I)[Acc ↦ v][Wd ↦ []] := by
    funext k
    chain_at k [Wd, Acc]
  have h' : Acc ≠ Wd := Ne.symm h
  have e2 : (start I)[Acc ↦ v][Wd ↦ []] = (start I)[Acc ↦ v] := by
    funext k
    chain_at k [Wd, Acc]
  have r : Runs (dropAll Wd) ((start I)[Wd ↦ unary w][Acc ↦ enc w 0][Acc ↦ v])
      (((start I)[Wd ↦ unary w][Acc ↦ enc w 0][Acc ↦ v])[Wd ↦ []]) ((unary w).length + 1) :=
    dropAll_eq (unary w) (s := (start I)[Wd ↦ unary w][Acc ↦ enc w 0][Acc ↦ v]) (by simp [*])
  exact ⟨_, by simp, r.congr (by rw [e1, e2]) rfl⟩

/-- A round of the order stage with a stage: the stage leaves the word of the round's
value on its stack and the unit adds it to the accumulator word. -/
theorem roundOf_runs (hr : Function.Injective r) (t : Stage (Port K) r Wd Out val)
    (T Acc : Port K) (u : Arith.Wiring (Port K))
    (hnd : (Out :: Acc :: T :: u.list).Nodup) (hsub : ∀ A ∈ T :: u.list, A ∈ t.scratch)
    (hAcc : ∀ y, r y ≠ Acc) (hAW : Acc ≠ Wd) (hAs : Acc ∉ Wd :: Out :: t.scratch)
    (I : Input) (j : ℕ) (hj : j < Loop.rounds I) (hv : Loop.valid I j = true)
    (b : Store (Port K)) (hb : ∀ A ∈ t.scratch, b A = []) (hOut : b Out = []) (x : ℕ) :
    RunsLE (roundOf t.toStageData Out Acc T u)
      ((staged r I j Wd (t.width I.n) b)[Acc ↦ enc (t.width I.n) x])
      ((staged r I j Wd (t.width I.n) b)[Acc ↦ enc (t.width I.n) (x + val I j)])
      (roundCostOf t.toStageData I) := by
  have hnd' := hnd
  nodup_ne hnd'
  have hAO : Acc ≠ Out := fun e => hAs (by simp [← e])
  have hWd : ∀ y, r y ≠ Wd := t.ne_r Wd (by simp)
  have hb' : ∀ A ∈ t.scratch, (b[Acc ↦ enc (t.width I.n) x]) A = [] := by
    intro A hA
    rw [Function.update_of_ne (fun e => hAs (by simp [← e, hA]))]
    exact hb A hA
  have hOut' : (b[Acc ↦ enc (t.width I.n) x]) Out = [] := by
    rw [Function.update_of_ne (fun e => hAs (by simp [e]))]
    exact hOut
  -- the store of the round is the stage's store on the accumulator's store
  have e0 : (staged r I j Wd (t.width I.n) b)[Acc ↦ enc (t.width I.n) x] =
      staged r I j Wd (t.width I.n) (b[Acc ↦ enc (t.width I.n) x]) := by
    simp only [staged]
    rw [base_update hr I j Wd Acc _ b _ hAcc hWd hAW]
    exact Function.update_comm (hAcc .census) _ _ _
  have h1 : RunsLE t.flow (staged r I j Wd (t.width I.n) (b[Acc ↦ enc (t.width I.n) x]))
      ((staged r I j Wd (t.width I.n) (b[Acc ↦ enc (t.width I.n) x]))
        [Out ↦ enc (t.width I.n) (val I j)])
      (t.cost I) :=
    t.runs I j hj hv _ hb' hOut'
  have hem : ∀ A ∈ T :: u.list,
      ((staged r I j Wd (t.width I.n) (b[Acc ↦ enc (t.width I.n) x]))
        [Out ↦ enc (t.width I.n) (val I j)]) A = [] := by
    intro A hA
    have hA' : A ∈ t.scratch := hsub A hA
    have hne : ∀ y, r y ≠ A := t.ne_r A (by simp [hA'])
    have hO : A ≠ Out := fun e => (List.nodup_cons.mp (List.nodup_cons.mp t.nodup).2).1 (e ▸ hA')
    have hW : A ≠ Wd := fun e => (List.nodup_cons.mp t.nodup).1 (List.mem_cons_of_mem _ (e ▸ hA'))
    simp only [staged, Function.update_of_ne hO, Function.update_of_ne (Ne.symm (hne .census))]
    rw [base_other r I j Wd _ _ hne hW, Function.update_of_ne (fun e => hAs (by simp [← e, hA']))]
    exact hb A hA'
  have hSA : ((staged r I j Wd (t.width I.n) (b[Acc ↦ enc (t.width I.n) x]))
      [Out ↦ enc (t.width I.n) (val I j)]) Acc = enc (t.width I.n) x := by
    simp only [staged, Function.update_of_ne hAO, Function.update_of_ne (Ne.symm (hAcc .census))]
    rw [base_other r I j Wd _ _ hAcc hAW]
    simp
  have h2 : Runs (addToFlow u Out Acc T)
      ((staged r I j Wd (t.width I.n) (b[Acc ↦ enc (t.width I.n) x]))
        [Out ↦ enc (t.width I.n) (val I j)])
      (((staged r I j Wd (t.width I.n) (b[Acc ↦ enc (t.width I.n) x]))
        [Out ↦ enc (t.width I.n) (val I j)])[Out ↦ []]
        [Acc ↦ enc (t.width I.n) (x + val I j)]) (8 * t.width I.n + 8) :=
    addToFlow_runs u hnd (t.width I.n) x (val I j) hSA
      (by simp only [staged]; exact base_out r I j Wd Out _ _ _ _)
      (fun A hA => hem A (by simp [hA])) (hem T (by simp))
  -- the final store is the round's store with the new accumulator word
  have hOW : Out ≠ Wd := fun e => (List.nodup_cons.mp t.nodup).1 (by simp [← e])
  have hX : (staged r I j Wd (t.width I.n) (b[Acc ↦ enc (t.width I.n) x])) Out = [] := by
    simp only [staged, Function.update_of_ne (Ne.symm (t.ne_r Out (by simp) .census))]
    rw [base_other r I j Wd _ _ (t.ne_r Out (by simp)) hOW,
      Function.update_of_ne (fun e => hAs (by simp [e]))]
    exact hOut
  have eOut : ((staged r I j Wd (t.width I.n) (b[Acc ↦ enc (t.width I.n) x]))[Out ↦ []]) =
      staged r I j Wd (t.width I.n) (b[Acc ↦ enc (t.width I.n) x]) :=
    update_empty_eq _ Out hX
  have eend : (((staged r I j Wd (t.width I.n) (b[Acc ↦ enc (t.width I.n) x]))
        [Out ↦ enc (t.width I.n) (val I j)])[Out ↦ []]
        [Acc ↦ enc (t.width I.n) (x + val I j)]) =
      (staged r I j Wd (t.width I.n) b)[Acc ↦ enc (t.width I.n) (x + val I j)] := by
    rw [Function.update_idem, eOut]
    simp only [staged]
    rw [Function.update_comm (hAcc .census) _ _ _, Function.update_comm (hAcc .census) _ _ _]
    rw [← base_update hr I j Wd Acc _ (b[Acc ↦ enc (t.width I.n) x]) _ hAcc hWd hAW,
      Function.update_idem, ← base_update hr I j Wd Acc _ b _ hAcc hWd hAW]
  rw [e0]
  exact (h1.seq (h2.le le_rfl)).congr rfl eend (by simp only [roundCostOf, Stage.toStageData]; omega)

/-! ### A round as the order stage sees it -/

/-- The store of a round of the order stage begun on the prepared store, as a stage
sees it. The bit length and the accumulator are work stacks outside the register file. -/
theorem roundStore_base (hr : Function.Injective r) (hw : r .width = .size)
    (ht : r .table = .source) {I : Input} {j : ℕ} (hj : j < Loop.rounds I)
    (a a' : K) {w x : ℕ} {C : List Bool}
    (hne : ∀ y, r y ≠ Port.work a) (hne' : ∀ y, r y ≠ Port.work a') (hWA : a ≠ a') :
    ((Ctrl.roundStore r I ((start I)[Port.work a ↦ unary w][Port.work a' ↦ enc w 0]) j)
      [r .census ↦ C])[Port.work a' ↦ enc w x] =
      (base r I j (Port.work a) w
        ((start I)[Port.work a ↦ unary w][Port.work a' ↦ enc w 0][Port.work a' ↦ enc w x]))
        [r .census ↦ C] := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have hx : ∀ y : Loop.Reg, y ≠ Loop.Reg.width → y ≠ Loop.Reg.table → start I (r y) = [] := by
    intro y h1 h2
    exact start_ne I (k := r y) (fun e => h1 (hr.eq_iff.mp (e.trans hw.symm)))
      (fun e => h2 (hr.eq_iff.mp (e.trans ht.symm)))
  have z1 : start I (r .core) = [] := hx _ (by decide) (by decide)
  have z2 : start I (r .word) = [] := hx _ (by decide) (by decide)
  have z3 : start I (r .bound) = [] := hx _ (by decide) (by decide)
  have z4 : start I (r .size) = [] := hx _ (by decide) (by decide)
  have z5 : start I (r .census) = [] := hx _ (by decide) (by decide)
  have z6 : start I (Port.work a) = [] := rfl
  have z7 : start I (Port.work a') = [] := rfl
  have hwne : ∀ y : Loop.Reg, y ≠ Loop.Reg.width → r y ≠ Port.size := by
    intro y hy e
    exact hy (hr.eq_iff.mp (e.trans hw.symm))
  have htne : ∀ y : Loop.Reg, y ≠ Loop.Reg.table → r y ≠ Port.source := by
    intro y hy e
    exact hy (hr.eq_iff.mp (e.trans ht.symm))
  have c1 : r .word ≠ Port.size := hwne .word (by decide)
  have c2 : r .bound ≠ Port.size := hwne .bound (by decide)
  have c3 : r .core ≠ Port.size := hwne .core (by decide)
  have c4 : r .census ≠ Port.size := hwne .census (by decide)
  have c5 : r .size ≠ Port.size := hwne .size (by decide)
  have d1 : r .word ≠ Port.source := htne .word (by decide)
  have d2 : r .bound ≠ Port.source := htne .bound (by decide)
  have d3 : r .core ≠ Port.source := htne .core (by decide)
  have d4 : r .census ≠ Port.source := htne .census (by decide)
  have d5 : r .size ≠ Port.source := htne .size (by decide)
  have e1 : Port.size ≠ r .word := Ne.symm c1
  have e2 : Port.size ≠ r .bound := Ne.symm c2
  have e3 : Port.size ≠ r .core := Ne.symm c3
  have e4 : Port.size ≠ r .census := Ne.symm c4
  have e5 : Port.size ≠ r .size := Ne.symm c5
  have f1 : Port.source ≠ r .word := Ne.symm d1
  have f2 : Port.source ≠ r .bound := Ne.symm d2
  have f3 : Port.source ≠ r .core := Ne.symm d3
  have f4 : Port.source ≠ r .census := Ne.symm d4
  have f5 : Port.source ≠ r .size := Ne.symm d5
  have sw : ∀ y, Port.work a ≠ r y := fun y => Ne.symm (hne y)
  have sw' : ∀ y, Port.work a' ≠ r y := fun y => Ne.symm (hne' y)
  have hWA' : Port.work a' ≠ Port.work a := fun e => hWA (Port.work.inj e).symm
  have hWA'' : Port.work a ≠ Port.work a' := fun e => hWA (Port.work.inj e)
  have hs := start_size (K := K) I
  have hsrc := start_source (K := K) I
  clear hx hwne htne
  funext k
  simp only [Ctrl.roundStore, Loop.start, base, Function.update_apply]
  simp only [hj, ite_true]
  chain_at k [r .word, r .bound, r .size, r .core, r .census, Port.work a', Port.work a, Port.size, Port.source]

/-! ### The consumer of a term stage -/

theorem consumer_pre (hw : r .width = .size) (t : Term (Port K) r Wd Out) (W' Acc T : Port K)
    (u : Arith.Wiring (Port K))
    (hwork : ∀ A ∈ Wd :: Out :: W' :: Acc :: t.scratch, ∃ a, A = Port.work a)
    (hnd : (Wd :: W' :: Out :: Acc :: T :: u.list).Nodup) (I : Input) :
    RunsLE (preOf t.toStageData Wd W' Acc) (start I) (readyOf t.toStageData Wd Acc I) (preCostOf t.toStageData I) := by
  have hnd' := hnd
  nodup_ne hnd'
  have hz : ∀ A ∈ Wd :: Out :: W' :: Acc :: t.scratch, start I A = [] := by
    intro A hA
    obtain ⟨a, rfl⟩ := hwork A hA
    rfl
  exact preOf_runs t W' Acc (by nodup_intro) I (by rw [hw]; exact start_size I)
    (hz Wd (by simp)) (hz W' (by simp)) (hz Acc (by simp)) (fun A hA => hz A (by simp [hA]))

theorem consumer_zero (t : Term (Port K) r Wd Out) (Wd Acc : Port K) (I : Input) :
    (readyOf t.toStageData Wd Acc I) Acc = enc (t.width I.n) 0 :=
  readyOf_zero t Wd Acc I

theorem consumer_round (hr : Function.Injective r) (hw : r .width = .size)
    (ht : r .table = .source) (t : Term (Port K) r Wd Out) (W' T Acc : Port K)
    (u : Arith.Wiring (Port K))
    (hwork : ∀ A ∈ Wd :: Out :: W' :: Acc :: t.scratch, ∃ a, A = Port.work a)
    (hne : ∀ A ∈ Wd :: Out :: W' :: Acc :: t.scratch, ∀ y, r y ≠ A)
    (hnd : (Wd :: W' :: Out :: Acc :: T :: u.list).Nodup)
    (hAs : Acc ∉ Wd :: Out :: t.scratch) (hsub : ∀ A ∈ T :: u.list, A ∈ t.scratch)
    (I : Input) (j : ℕ) (hj : j < Loop.rounds I) (hv : Loop.valid I j = true) (x : ℕ) :
    RunsLE (roundOf t.toStageData Out Acc T u)
      (((Ctrl.roundStore r I (readyOf t.toStageData Wd Acc I) j)[r .census ↦ ulist (Loop.roundCensus I j)])
        [Acc ↦ enc (t.width I.n) x])
      (((Ctrl.roundStore r I (readyOf t.toStageData Wd Acc I) j)[r .census ↦ ulist (Loop.roundCensus I j)])
        [Acc ↦ enc (t.width I.n) (x + fixedNat (pick (Exec.core I) (Loop.tuple I j)))])
      (roundCostOf t.toStageData I) := by
  have hz : ∀ A ∈ Wd :: Out :: W' :: Acc :: t.scratch, start I A = [] := by
    intro A hA
    obtain ⟨a, rfl⟩ := hwork A hA
    rfl
  have hAcc : ∀ y, r y ≠ Acc := hne Acc (by simp)
  have hWd : ∀ y, r y ≠ Wd := hne Wd (by simp)
  have hWA : Wd ≠ Acc := fun e => (List.nodup_cons.mp hnd).1 (by simp [e])
  have hAW : Acc ≠ Wd := Ne.symm hWA
  obtain ⟨aW, rfl⟩ := hwork Wd (by simp)
  obtain ⟨aA, rfl⟩ := hwork Acc (by simp)
  have hWA' : aW ≠ aA := fun e => hWA (by rw [e])
  -- on the prepared store, the stage's output stack and scratch stacks are empty
  have hB : ∀ A ∈ Out :: t.scratch,
      ((start I)[Port.work aW ↦ unary (t.width I.n)][Port.work aA ↦ enc (t.width I.n) 0]) A = [] := by
    intro A hA
    have h1 : A ≠ Port.work aW := by
      rcases List.mem_cons.mp hA with h | h
      · exact fun e => (List.nodup_cons.mp t.nodup).1 (by simp [← e, ← h])
      · exact fun e => (List.nodup_cons.mp t.nodup).1 (List.mem_cons_of_mem _ (e ▸ h))
    have h2 : A ≠ Port.work aA := by
      rcases List.mem_cons.mp hA with h | h
      · exact fun e => hAs (by simp [← e, ← h])
      · exact fun e => hAs (by simp [← e, h])
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
    rcases List.mem_cons.mp hA with h | h
    · exact hz A (by simp [h])
    · exact hz A (by simp [h])
  have hnd2 : (Out :: Port.work aA :: T :: u.list).Nodup :=
    (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
  have r1 := roundOf_runs hr t T (Port.work aA) u hnd2 hsub hAcc hAW hAs I j hj hv
    ((start I)[Port.work aW ↦ unary (t.width I.n)][Port.work aA ↦ enc (t.width I.n) 0])
    (fun A hA => hB A (List.mem_cons_of_mem _ hA)) (hB Out (by simp)) x
  have e0 := roundStore_base hr hw ht hj aW aA (w := t.width I.n) (x := x)
    (C := ulist (Loop.roundCensus I j)) hWd hAcc hWA'
  have e1 := roundStore_base hr hw ht hj aW aA (w := t.width I.n)
    (x := x + fixedNat (pick (Exec.core I) (Loop.tuple I j))) (C := ulist (Loop.roundCensus I j))
    hWd hAcc hWA'
  simp only [readyOf, Stage.toStageData]
  refine r1.congr ?_ ?_ le_rfl
  · simp only [staged]
    rw [Function.update_comm (hAcc .census) _ _ _,
      ← base_update hr I j (Port.work aW) (Port.work aA) _
        ((start I)[Port.work aW ↦ unary (t.width I.n)][Port.work aA ↦ enc (t.width I.n) 0]) _
        hAcc hWd hAW]
    exact e0.symm
  · rw [← Nat.cast_add x (fixedNat (pick (Exec.core I) (Loop.tuple I j)))]
    simp only [staged]
    rw [Function.update_comm (hAcc .census) _ _ _,
      ← base_update hr I j (Port.work aW) (Port.work aA) _
        ((start I)[Port.work aW ↦ unary (t.width I.n)][Port.work aA ↦ enc (t.width I.n) 0]) _
        hAcc hWd hAW, e1]

theorem consumer_post (t : Term (Port K) r Wd Out) (W' Acc T : Port K)
    (u : Arith.Wiring (Port K))
    (hwork : ∀ A ∈ Wd :: Out :: W' :: Acc :: t.scratch, ∃ a, A = Port.work a)
    (hnd : (Wd :: W' :: Out :: Acc :: T :: u.list).Nodup) (I : Input) (v : List Bool) :
    RunsLE (postOf Wd) ((readyOf t.toStageData Wd Acc I)[Acc ↦ v]) ((start I)[Acc ↦ v]) (postCostOf t.toStageData I) := by
  have hz : start I Wd = [] := by
    obtain ⟨a, rfl⟩ := hwork Wd (by simp)
    rfl
  have hWA : Wd ≠ Acc := fun e => (List.nodup_cons.mp hnd).1 (by simp [e])
  exact postOf_runs Wd Acc I (t.width I.n) hWA hz v

/-- Expose the executable preparation, round and cleanup of a term stage. -/
noncomputable def makeConsumer (hr : Function.Injective r) (hw : r .width = .size) (ht : r .table = .source)
    (t : Term (Port K) r Wd Out) (W' Acc T : Port K) (u : Arith.Wiring (Port K))
    (hwork : ∀ A ∈ Wd :: Out :: W' :: Acc :: t.scratch, ∃ a, A = Port.work a)
    (hne : ∀ A ∈ Wd :: Out :: W' :: Acc :: t.scratch, ∀ y, r y ≠ A)
    (hnd : (Wd :: W' :: Out :: Acc :: T :: u.list).Nodup)
    (hAs : Acc ∉ Wd :: Out :: t.scratch)
    (hsub : ∀ A ∈ T :: u.list, A ∈ t.scratch) :
    Consumer K r Acc :=
  { pre := preOf t.toStageData Wd W' Acc
    round := roundOf t.toStageData Out Acc T u
    post := postOf Wd
    width := t.width
    ready := readyOf t.toStageData Wd Acc
    preCost := preCostOf t.toStageData
    roundCost := roundCostOf t.toStageData
    postCost := postCostOf t.toStageData
    width_ok := fun I => by rw [Ctrl.total_nat]; exact t.count_lt I
    pre_runs := fun I => consumer_pre hw t W' Acc T u hwork hnd I
    ready_encoded := fun I => readyOf_encoded hr hw ht t hne I
    ready_zero := fun I => consumer_zero t Wd Acc I
    round_runs := fun I j hj hv x => consumer_round hr hw ht t W' T Acc u hwork hne hnd hAs hsub I j hj hv x
    post_runs := fun I => consumer_post t W' Acc T u hwork hnd I _ }

/-- There is a consumer of a term stage: its rounds add the term of the core order to
the accumulator word, and its costs are those of the stage's flows. -/
theorem consumerOf (hr : Function.Injective r) (hw : r .width = .size) (ht : r .table = .source)
    (t : Term (Port K) r Wd Out) (W' Acc T : Port K) (u : Arith.Wiring (Port K))
    (hwork : ∀ A ∈ Wd :: Out :: W' :: Acc :: t.scratch, ∃ a, A = Port.work a)
    (hne : ∀ A ∈ Wd :: Out :: W' :: Acc :: t.scratch, ∀ y, r y ≠ A)
    (hnd : (Wd :: W' :: Out :: Acc :: T :: u.list).Nodup)
    (hAs : Acc ∉ Wd :: Out :: t.scratch)
    (hsub : ∀ A ∈ T :: u.list, A ∈ t.scratch) :
    ∃ c : Consumer K r Acc, c.roundCost = roundCostOf t.toStageData ∧ c.preCost = preCostOf t.toStageData ∧
      c.postCost = postCostOf t.toStageData ∧ c.width = t.width :=
  ⟨makeConsumer hr hw ht t W' Acc T u hwork hne hnd hAs hsub,
    rfl, rfl, rfl, rfl⟩

/-! ### The uniform bound -/

/-- The addition to the accumulator at a bit length below `F (n+1)^ww`. -/
theorem add_bound {w F n ww : ℕ} (hw : w ≤ F * (n+1)^ww) :
    8*w + 8 ≤ (8*F + 8) * (n+1)^(ww+1) := by
  have hy : 1 ≤ n+1 := by omega
  have h1 : 1 ≤ (n+1)^ww := pow_ge_one _ _ hy
  have h2 : (8*F + 8) * (n+1)^ww ≤ (8*F + 8) * (n+1)^(ww+1) :=
    mul_pow_le (X := n+1) (by omega) (by omega)
  calc 8*w + 8 ≤ 8*(F*(n+1)^ww) + 8*((n+1)^ww) := by omega
    _ = (8*F + 8) * (n+1)^ww := by ring
    _ ≤ (8*F + 8) * (n+1)^(ww+1) := h2

/-- The preparation, the cleanup and the width, at bounds in powers of `n+1`. -/
theorem pre_bound {c wd wc W wf ww n : ℕ} (hc : c ≤ wc * (n+1)^wd) (hW : W ≤ wf * (n+1)^ww) :
    c + 5*W + 3 ≤ (wc + 5*(wf+1) + 3) * (n+1)^(max wd ww) := by
  have hy : 1 ≤ n+1 := by omega
  have hM1 : 1 ≤ (n+1)^(max wd ww) := pow_ge_one _ _ hy
  have hMw : (n+1)^ww ≤ (n+1)^(max wd ww) := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  have hMd : (n+1)^wd ≤ (n+1)^(max wd ww) := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have hW' : W ≤ (wf+1) * (n+1)^ww := hW.trans (Nat.mul_le_mul_right _ (by omega))
  calc c + 5*W + 3
      ≤ (wc*(n+1)^wd + 5*((wf+1)*(n+1)^ww)) + 3*((n+1)^(max wd ww)) :=
        Nat.add_le_add (Nat.add_le_add hc (Nat.mul_le_mul_left 5 hW')) (Nat.mul_le_mul_left 3 hM1)
    _ ≤ (wc*((n+1)^(max wd ww)) + 5*((wf+1)*((n+1)^(max wd ww)))) + 3*((n+1)^(max wd ww)) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left wc hMd)
          (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left _ hMw))) le_rfl
    _ = (wc + 5*(wf+1) + 3) * ((n+1)^(max wd ww)) := by ring

omit [DecidableEq K] in
/-- A round costs at most `rc k (L+1)^e` for `rc k = tc k + 8(F+1) + 8` and
`e = max te (ww+1)`. -/
theorem roundCost_bound (d : StageData (Port K)) (I : Input)
    (tc : ℕ → ℕ) (k te wf ww : ℕ)
    (hcost : d.cost I ≤ tc k * ((encodeInput I).length + 1)^te)
    (hwidth : d.width I.n ≤ wf * (I.n+1)^ww) :
    roundCostOf d I ≤
      (tc k + (8*(wf+1) + 8)) * ((encodeInput I).length + 1) ^ max te (ww+1) := by
  have hLy : I.n + 1 ≤ (encodeInput I).length + 1 := by
    rw [HasseVertexCoverFPT.input_length]
    omega
  have hL0 : 0 < (encodeInput I).length + 1 := by omega
  have hW : d.width I.n ≤ (wf+1) * (I.n+1)^ww := hwidth.trans (Nat.mul_le_mul_right _ (by omega))
  have h2 : 8 * d.width I.n + 8 ≤ (8*(wf+1) + 8) * (I.n+1)^(ww+1) := add_bound hW
  have h3 : (8*(wf+1) + 8) * (I.n+1)^(ww+1) ≤
      (8*(wf+1) + 8) * ((encodeInput I).length + 1)^(ww+1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLy _)
  have h4 : (8*(wf+1) + 8) * ((encodeInput I).length + 1)^(ww+1) ≤
      (8*(wf+1) + 8) * ((encodeInput I).length + 1) ^ max te (ww+1) :=
    mul_pow_le (X := (encodeInput I).length + 1) hL0 (Nat.le_max_right _ _)
  have h1 : tc k * ((encodeInput I).length + 1)^te ≤
      tc k * ((encodeInput I).length + 1) ^ max te (ww+1) :=
    mul_pow_le (X := (encodeInput I).length + 1) hL0 (Nat.le_max_left _ _)
  simp only [roundCostOf]
  calc d.cost I + 8 * d.width I.n + 8 = d.cost I + (8 * d.width I.n + 8) := by ring
    _ ≤ tc k * ((encodeInput I).length + 1)^te + (8*(wf+1) + 8) * (I.n+1)^(ww+1) :=
        Nat.add_le_add hcost h2
    _ ≤ tc k * ((encodeInput I).length + 1) ^ max te (ww+1) +
        (8*(wf+1) + 8) * ((encodeInput I).length + 1) ^ max te (ww+1) :=
        Nat.add_le_add h1 (h3.trans h4)
    _ = (tc k + (8*(wf+1) + 8)) * ((encodeInput I).length + 1) ^ max te (ww+1) := by ring

omit [DecidableEq K] in
/-- The preparation, the cleanup and the width cost at most `pf (L+1)^pd` for
`pf = wc + 5(wf+1) + 3` and `pd = max wd ww`. -/
theorem preCost_bound (d : StageData (Port K)) (I : Input)
    (wc wd wf ww : ℕ)
    (hwc : d.widthCost I.n ≤ wc * (I.n+1)^wd) (hwidth : d.width I.n ≤ wf * (I.n+1)^ww) :
    preCostOf d I + postCostOf d I + d.width I.n ≤
      (wc + 5*(wf+1) + 3) * ((encodeInput I).length + 1) ^ max wd ww := by
  have hLy : I.n + 1 ≤ (encodeInput I).length + 1 := by
    rw [HasseVertexCoverFPT.input_length]
    omega
  have h := pre_bound hwc hwidth
  have h' : (wc + 5*(wf+1) + 3) * (I.n+1)^(max wd ww) ≤
      (wc + 5*(wf+1) + 3) * ((encodeInput I).length + 1)^(max wd ww) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLy _)
  have e : preCostOf d I + postCostOf d I + d.width I.n = d.widthCost I.n + 5 * d.width I.n + 3 := by
    simp only [preCostOf, postCostOf]
    omega
  rw [e]
  exact h.trans h'

section
variable [Fintype K] (W' Acc T : Port K) (u : Arith.Wiring (Port K))
    (hr : Function.Injective r) (hw : r .width = .size) (ht : r .table = .source)
    (t : Term (Port K) r Wd Out)
    (hwork : ∀ A ∈ Wd :: Out :: W' :: Acc :: t.scratch, ∃ a, A = Port.work a)
    (hne : ∀ A ∈ Wd :: Out :: W' :: Acc :: t.scratch, ∀ y, r y ≠ A)
    (hnd : (Wd :: W' :: Out :: Acc :: T :: u.list).Nodup)
    (hAs : Acc ∉ Wd :: Out :: t.scratch)
    (hsub : ∀ A ∈ T :: u.list, A ∈ t.scratch)
    (tc : ℕ → ℕ) (te wf ww wc wd : ℕ) (htc : Nat.Primrec tc)
    (hcost : ∀ I k, hasCoverAtMost I k → t.cost I ≤ tc k * ((encodeInput I).length + 1)^te)
    (hwidth : ∀ n, t.width n ≤ wf * (n+1)^ww)
    (hwc : ∀ n, t.widthCost n ≤ wc * (n+1)^wd)
include W' Acc T u hr hw ht t hwork hne hnd hAs hsub tc te wf ww wc wd htc hcost hwidth hwc

/-- A term stage whose rounds cost at most `tc k (L+1)^te`, whose width is at most
`wf (n+1)^ww` and whose width flow costs at most `wc (n+1)^wd` gives the headline: the
consumer computes the count within `factor rc pf k (L+1)^(exponent e pd)` transitions,
where `rc k = tc k + 8(wf+1) + 8`, `pf = wc + 5(wf+1) + 3`, `e = max te (ww+1)` and
`pd = max wd ww`. -/
theorem time_of_stage : BooleanTime (max 1 (exponent (max te (ww+1)) (max wd ww))) := by
  obtain ⟨c, e1, e2, e3, e4⟩ :=
    consumerOf hr hw ht t W' Acc T u hwork hne hnd hAs hsub
  refine Ctrl.time_of_consumer r Acc hr hw ht (fun y => hne Acc (by simp) y)
    (hwork Acc (by simp)) c
    (fun k => tc k + (8*(wf+1) + 8)) (fun _ => wc + 5*(wf+1) + 3) (max te (ww+1)) (max wd ww)
    (HasseCounting.plus htc (Nat.Primrec.const (8*(wf+1) + 8)))
    (Nat.Primrec.const (wc + 5*(wf+1) + 3)) ?_ ?_
  · intro I k hk
    rw [e1]
    exact roundCost_bound t.toStageData I tc k te wf ww (hcost I k hk) (hwidth I.n)
  · intro I k hk
    rw [e2, e3, e4]
    exact preCost_bound t.toStageData I wc wd wf ww (hwc I.n) (hwidth I.n)

theorem headline_of_stage : HasseCoverCountingFPT :=
  (time_of_stage W' Acc T u hr hw ht t hwork hne hnd
    hAs hsub tc te wf ww wc wd htc hcost hwidth hwc).original

end

section
variable [Fintype K] (i : Interp (Port K) r Wd Out) (u : Arith.Wiring (Port K))
    (X W2 N N' One Cn T' T'' : Port K)
    (hnd' : (r .census :: X :: Wd :: W2 :: N :: N' :: One :: Cn :: Out :: T' :: T'' :: u.list).Nodup)
    (hsub' : ∀ A ∈ X :: W2 :: N :: N' :: One :: Cn :: T' :: T'' :: u.list, A ∈ i.scratch)
    (W' Acc T : Port K)
    (hr : Function.Injective r) (hw : r .width = .size) (ht : r .table = .source)
    (hwork : ∀ A ∈ Wd :: Out :: W' :: Acc :: i.scratch, ∃ a, A = Port.work a)
    (hne : ∀ A ∈ Wd :: Out :: W' :: Acc :: i.scratch, ∀ y, r y ≠ A)
    (hnd : (Wd :: W' :: Out :: Acc :: T :: u.list).Nodup)
    (hAs : Acc ∉ Wd :: Out :: i.scratch)
    (hsub : ∀ A ∈ T :: u.list, A ∈ i.scratch)
    (tc : ℕ → ℕ) (te wf ww wc wd : ℕ) (htc : Nat.Primrec tc)
    (hcost : ∀ I k, hasCoverAtMost I k → i.cost I ≤ tc k * ((encodeInput I).length + 1)^te)
    (hwidth : ∀ n, i.width n ≤ wf * (n+1)^ww)
    (hwc : ∀ n, i.widthCost n ≤ wc * (n+1)^wd)
include i u X W2 N N' One Cn T' T'' hnd' hsub' W' Acc T hr hw ht hwork hne hnd hAs hsub tc te wf ww wc wd htc hcost hwidth hwc

/-- An interpolation stage with the same bounds gives the headline. Its term stage
appends the factorial factor, which costs `(n + T + 1)` transitions per `(16w + 23 +
mulCost w)`, so its rounds cost at most `(tc k + C (2k+1)^2) (L+1)^max te (max 1 (2ww))` for
`C = 4(2(wf+1)² + 23(wf+1) + 28)`. -/
theorem time_of_interp : BooleanTime
    (max 1 (exponent (max (max te (max 1 (2*ww))) (ww+1)) (max wd ww))) := by
  obtain ⟨t, e1, e2, e3, e5, e6, e4⟩ := termOf i u X W2 N N' One Cn T' T'' hnd' hsub'
  have hcost' : ∀ I k, hasCoverAtMost I k →
      t.cost I ≤ (fun k => tc k + (4 * (2*(wf+1)*(wf+1) + 23*(wf+1) + 28)) * (2*k+1)^2) k *
        ((encodeInput I).length + 1) ^ max te (max 1 (2*ww)) := by
    intro I k hk
    rw [e4]
    exact termCost_le i I hk tc te wf ww (hcost I k hk) (hwidth I.n)
  refine time_of_stage (K := K) W' Acc T u hr hw ht t (by rw [e5]; exact hwork)
    (by rw [e5]; exact hne) hnd (by rw [e5]; exact hAs)
    (by rw [e5]; exact hsub) _ (max te (max 1 (2*ww))) wf ww wc wd ?_ hcost' ?_ ?_
  · exact HasseCounting.plus htc
      (HasseCounting.times (Nat.Primrec.const (4 * (2*(wf+1)*(wf+1) + 23*(wf+1) + 28)))
        (HasseCounting.power
          (HasseCounting.plus (HasseCounting.times (Nat.Primrec.const 2) Nat.Primrec.id)
            (Nat.Primrec.const 1))
          (Nat.Primrec.const 2)))
  · intro n
    rw [e1]
    exact hwidth n
  · intro n
    rw [e3]
    exact hwc n

theorem headline_of_interp : HasseCoverCountingFPT :=
  (time_of_interp i u X W2 N N' One Cn T' T'' hnd' hsub' W' Acc T hr
    hw ht hwork hne hnd hAs hsub tc te wf ww wc wd htc hcost hwidth hwc).original

end

end HasseCounting.Stack.Cons
