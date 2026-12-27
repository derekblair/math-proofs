import HasseLagrange
import HasseLagrangeTime
import HassePoints

/-! The evaluation stage of a points stage, and the points stage from an evaluation stage
and the Lagrange stage. An **evaluation stage** is the remaining obligation of the points
stage: in a round on a core order, its flow starts from the grid store that the grid stage
leaves and ends with the interpolation values at the retained grid points as integer pairs
over one common denominator, in the form the Lagrange stage reads: the records of the
pairs, their number, the common denominator and the width of the pairs on the input
stacks of the Lagrange stage, every other stack of that stage empty, and the grid's own
stacks empty again. Its pairs must be the evaluator's point values `Exec.point` of the
round's order at distinct positive points enumerating the grid, so that the unreduced
Lagrange sum of the pairs is the interpolation value. Given bounds on the magnitudes and a
pair width beyond the bit bound of the accumulated pair, the Lagrange stage then leaves the
word of the interpolation value, and the two flows in sequence are a points stage. -/
open HasseCounting.Stack.Lagrange

namespace HasseCounting.Stack.Points

open HasseVertexCoverFPT Odometer Arith Routines Loop Ctrl
open Layout Grid Minor Det Records
open CoMoMRecursiveEvaluator CoMoMGenericMinors
open HasseCounting.Stack.Cons

variable {K : Type} [DecidableEq K] {r : Loop.Reg → K} {ρ : Layout.Reg → K}
  {l : Lag K} {Wd Out : K} {width : ℕ → ℕ}

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-! ### The Lagrange stage from the value and the magnitudes -/

/-- The Lagrange stage in terms of the value of the unreduced Lagrange sum: given the value,
the bounds on the numerators, the common denominator and the points, and a pair width beyond
the bit bound of the accumulated pair, the stage leaves the word of the value on `out`, every
one of its stacks empty, and changes no other stack. -/
theorem lagrangeFlow_runs_of (l : Lag K)
    (hl : Function.Injective l) {Wp k w : ℕ} (hWp : 1 ≤ Wp) (hw : w ≤ Wp) {t : ℕ → ℕ}
    {a : ℕ → ℤ} {c : ℤ} {v : ℤ} (hval : lagrange t a c k = (v : ℚ))
    (hc : c ≠ 0) (hinj : ∀ i < k, ∀ i' < k, t i = t i' → i = i') (hv0 : 0 ≤ v) (hvw : v < 2^w)
    {A G β g : ℕ} (hA : ∀ i < k, |a i| ≤ A) (hcA : |c| ≤ A) (hG : ∀ j < k, (t j : ℤ) ≤ G)
    (hG1 : 1 ≤ G) (hβ : A ≤ 2^β) (hg : G < 2^g)
    (hWp' : lagBits k g β + 2 ≤ Wp)
    {s : Store K} {wd out : K} (hwd : ∀ x, l x ≠ wd) (hout : ∀ x, l x ≠ out)
    (hcnt : s (l HasseCounting.Stack.Lagrange.Reg.cnt) = unary k)
    (htab : s (l HasseCounting.Stack.Lagrange.Reg.tab) =
      (lagRecords Wp t a k).flatten)
    (hden : s (l HasseCounting.Stack.Lagrange.Reg.den) = enc Wp c)
    (hpw : s (l HasseCounting.Stack.Lagrange.Reg.pw) = unary Wp)
    (hempty : ∀ x : Lagrange.Reg,
      x ∉ HasseCounting.Stack.Lagrange.Reg.input → s (l x) = [])
    (hwd' : s wd = unary w) (hout' : s out = []) :
    FinalDrain (l Lagrange.Reg.kn) k (lagrangeFlow l wd out) s
      (s[l HasseCounting.Stack.Lagrange.Reg.cnt ↦ []][l HasseCounting.Stack.Lagrange.Reg.tab ↦ []]
        [l HasseCounting.Stack.Lagrange.Reg.den ↦ []][l HasseCounting.Stack.Lagrange.Reg.pw ↦ []]
        [out ↦ enc w v])
      (lagrangeTicks k Wp w (decide (lagAccN t a c k k < 0)) (decide (lagAccD t a c k k < 0))) := by
  have hd : ∀ i < k, lagDen t k i ≠ 0 :=
    fun i hi => lagDen_ne_zero hinj hi
  obtain ⟨hv, hDne⟩ := lagAcc_value t a hc k hd k le_rfl
  have hb := lagAcc_le_two_pow t a hA hcA hG hG1 hβ hg
  have hpow : ((2 ^ lagBits k g β : ℕ) : ℤ) < 2 ^ (Wp - 1) :=
    Nat.cast_lt.2 (Nat.pow_lt_pow_right (by decide) (by omega))
  refine lagrangeFlow_exact l hl hWp hw ?_ hDne hv0 hvw
    (lt_of_le_of_lt hb.1 hpow) (lt_of_le_of_lt hb.2 hpow) hwd hout hcnt htab hden hpw hempty hwd' hout'
  rw [hv]
  exact hval

/-! ### The store after the evaluation -/

/-- The store the evaluation stage leaves in a round: the Lagrange stage's inputs on their
stacks and its other stacks empty, the grid's own stacks empty again, the bit length and the
output as the grid stage left them, and every other stack as the grid stage left it. -/
structure Evaluated (r : Loop.Reg → K) (ρ : Layout.Reg → K)
    (l : Lag K) (I : Input) (j : ℕ) (Wd Out : K) (w : ℕ)
    (b : Store K) (t : ℕ → ℕ) (a : ℕ → ℤ) (c : ℤ) (k Wp : ℕ) (s : Store K) : Prop where
  /-- The number of pairs. -/
  cnt : s (l HasseCounting.Stack.Lagrange.Reg.cnt) = unary k
  /-- The records of the pairs. -/
  tab : s (l HasseCounting.Stack.Lagrange.Reg.tab) =
    (lagRecords Wp t a k).flatten
  /-- The common denominator. -/
  den : s (l HasseCounting.Stack.Lagrange.Reg.den) = enc Wp c
  /-- The width of the pairs. -/
  pw : s (l HasseCounting.Stack.Lagrange.Reg.pw) = unary Wp
  /-- Every other stack of the Lagrange stage is empty. -/
  lag : ∀ x : Lagrange.Reg,
    x ∉ HasseCounting.Stack.Lagrange.Reg.input → s (l x) = []
  /-- The grid's own stacks are empty again. -/
  grid : ∀ x : Layout.Reg, x ∉ [Layout.Reg.H, .Nv] → s (ρ x) = []
  /-- The bit length is as the grid stage left it. -/
  wd : s Wd = unary w
  /-- The output stack is empty. -/
  out : s Out = []
  /-- Every other stack is as the grid stage left it. -/
  other : ∀ A : K, (∀ x, l x ≠ A) → (∀ x : Layout.Reg, x ∉ [Layout.Reg.H, .Nv] → ρ x ≠ A) →
    A ≠ Wd → A ≠ Out → s A = gridded r ρ I j Wd w b A

/-- The registers the grid stage fills. -/
def gridRegs : List Layout.Reg :=
  [Layout.Reg.grid Grid.Reg.G, Layout.Reg.Wd, Layout.Reg.Qc, Layout.Reg.Pc, Layout.Reg.Dt,
    Layout.Reg.Bt, Layout.Reg.grid Grid.Reg.Mask]

theorem gridRegs_not_loop {x : Layout.Reg} (hx : x ∈ [Layout.Reg.H, .Nv]) : x ∉ gridRegs := by
  have h : x = Layout.Reg.H ∨ x = Layout.Reg.Nv := by
    rcases List.mem_cons.mp hx with h | h
    · exact Or.inl h
    · rcases List.mem_cons.mp h with h' | h'
      · exact Or.inr h'
      · nomatch h'
  rcases h with rfl | rfl <;> decide

theorem gridRegs_mem : ∀ x ∈ gridRegs, x ∉ [Layout.Reg.H, .Nv] := by
  intro x hx
  simp only [gridRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The grid stage changes only its own registers. -/
theorem gridded_other (ρ : Layout.Reg → K) (I : Input) (j : ℕ) (Wd : K) (w : ℕ) (b : Store K)
    {A : K} (hA : ∀ x ∈ gridRegs, ρ x ≠ A) :
    gridded r ρ I j Wd w b A = Cons.staged r I j Wd w b A := by
  have h1 : A ≠ ρ (Layout.Reg.grid Grid.Reg.G) := (hA _ (by decide)).symm
  have h2 : A ≠ ρ Layout.Reg.Wd := (hA _ (by decide)).symm
  have h3 : A ≠ ρ Layout.Reg.Qc := (hA _ (by decide)).symm
  have h4 : A ≠ ρ Layout.Reg.Pc := (hA _ (by decide)).symm
  have h5 : A ≠ ρ Layout.Reg.Dt := (hA _ (by decide)).symm
  have h6 : A ≠ ρ Layout.Reg.Bt := (hA _ (by decide)).symm
  have h7 : A ≠ ρ (Layout.Reg.grid Grid.Reg.Mask) := (hA _ (by decide)).symm
  simp only [gridded, gridOn, Function.update_apply, h1, h2, h3, h4, h5, h6, h7, ite_false]

/-- The bit length is on its stack in the store of a round. -/
theorem staged_wd (r : Loop.Reg → K) (I : Input) (j : ℕ) (Wd : K) (w : ℕ) (b : Store K)
    (hW : ∀ x, r x ≠ Wd) :
    Cons.staged r I j Wd w b Wd = unary w := by
  have hW' : ∀ x, Wd ≠ r x := fun x e => hW x e.symm
  simp only [Cons.staged, Cons.base, Function.update_apply, hW', ite_false, ite_true]

/-! ### Evaluation stages -/

/-- The core order of a round. -/
def order (I : Input) (j : ℕ) : List (Vertex I) := pick (Exec.core I) (Loop.tuple I j)

/-- The zero-one matrix of the round's core order. -/
noncomputable def roundD (I : Input) (j : ℕ) : Slot (order I j) → Alphabet (types (order I j).length) → ℚ :=
  HasseCounting.matrix (Exec.accept (order I j))

/-- The power matrix of the round's core order. -/
noncomputable def roundB (I : Input) (j : ℕ) : Slot (order I j) → Alphabet (types (order I j).length) → ℚ :=
  integerMatrix (fun i : Slot (order I j) => i.val) (Exec.exponent (types (order I j).length))

/-- The signed census of the round's core order. -/
noncomputable def roundP (I : Input) (j : ℕ) : Alphabet (types (order I j).length) → ℤ :=
  fun t => ((census (Exec.kind (order I j)) t : ℕ) : ℤ)

/-- An **evaluation stage** runs from the grid store to the store `Evaluated` above.
Its pairs give the values for the round's order at distinct positive points that
enumerate the grid. The common denominator is nonzero. The pair width must hold
the accumulated pair and cover the bit length of the interpolation stage. -/
structure EvalStage (K : Type) [DecidableEq K] (r : Loop.Reg → K) (ρ : Layout.Reg → K)
    (l : Lag K) (Wd Out : K) : Type 1 where
  /-- The retained grid points of an input, numbered below the count. -/
  points : Input → ℕ → ℕ
  /-- The numerators of the point values of a round over the common denominator. -/
  nums : Input → ℕ → ℕ → ℤ
  /-- The common denominator of the point values of a round. -/
  den : Input → ℕ → ℤ
  /-- The number of retained points. -/
  count : Input → ℕ
  /-- The width of the pairs. -/
  pwidth : Input → ℕ
  /-- The evaluation. -/
  flow : Flow K
  /-- A bound on the transitions of a round. -/
  cost : Input → ℕ
  /-- The stacks the flows use besides `Out`. -/
  scratch : List K
  nodup : (Wd :: Out :: scratch).Nodup
  ne_r : ∀ A ∈ Wd :: Out :: scratch, ∀ x, r x ≠ A
  /-- The layout registers are mounted on the scratch stacks. -/
  mounts : Mount r ρ Wd Out scratch
  /-- The Lagrange stage's stacks are scratch stacks, off the layout's. -/
  lag_mem : ∀ x, l x ∈ scratch
  lag_disj : ∀ x y, l x ≠ ρ y
  lag_inj : Function.Injective l
  /-- The points of an input are distinct. -/
  hinj : ∀ (I : Input) (i i' : ℕ), i < count I → i' < count I → points I i = points I i' → i = i'
  /-- The points are positive. -/
  hpos : ∀ (I : Input) (i : ℕ), i < count I → 0 < points I i
  /-- The pairs are the point values of the round's order at the points. -/
  hval : ∀ (I : Input) (j : ℕ) (i : ℕ), i < count I →
    ((nums I j i : ℚ) / (den I j : ℚ)) =
      Exec.point (types (order I j).length) (perturb (roundD I j) (roundB I j) ((points I i : ℚ)))
        (fun _ => 1) (roundP I j)
  /-- The points enumerate the grid of the round's order. -/
  himage : ∀ (I : Input) (j : ℕ), Exec.grid (roundD I j) (roundB I j) (Fintype.card (Vertex I)) =
    (Finset.range (count I)).image (fun i => (points I i : ℚ))
  /-- The common denominator is nonzero. -/
  hden : ∀ (I : Input) (j : ℕ), den I j ≠ 0
  /-- The pair width is at least the bit length of the interpolation stage. -/
  hwidth : ∀ I : Input, interpWidth I.n ≤ pwidth I
  /-- The magnitude bounds leave room for the accumulated pair at the chosen width. -/
  magnitudes : ∀ (I : Input) (j : ℕ), ∃ A G β g : ℕ,
    (∀ i < count I, |nums I j i| ≤ A ∧ (points I i : ℤ) ≤ G) ∧ |den I j| ≤ A ∧ 1 ≤ G ∧
      A ≤ 2^β ∧ G < 2^g ∧ lagBits (count I) g β + 2 ≤ pwidth I
  /-- In a round on a core order, the flow starts from the grid store and ends in the
  evaluated store, within the cost. -/
  runs : ∀ (I : Input) (j : ℕ), j < Loop.rounds I → Loop.valid I j = true →
      ∀ (b : Store K), (∀ A ∈ scratch, b A = []) → b Out = [] →
      ∃ s, Evaluated r ρ l I j Wd Out (interpWidth I.n) b (points I) (nums I j) (den I j)
        (count I) (pwidth I) s ∧
        RunsLE flow (gridded r ρ I j Wd (interpWidth I.n) b) s (cost I)

/-- The interpolation value of a core order of the input is below the count. -/
theorem interpNat_le_count (I : Input) (j : ℕ) (hj : j < Loop.rounds I)
    (hv : Loop.valid I j = true) : Cons.interpNat (order I j) ≤ count I := by
  have hpos : 0 < ∏ t, ((census (Exec.kind (order I j))) t).factorial :=
    CanonicallyOrderedAdd.prod_pos.mpr fun _ _ => Nat.factorial_pos _
  have h1 : Cons.interpNat (order I j) ≤
      HasseCounting.Stack.Ctrl.fixedNat (order I j) := by
    rw [Cons.fixedNat_interpNat (order I j)]
    exact Nat.le_mul_of_pos_right _ hpos
  have h3 : (if Loop.valid I j then HasseCounting.Stack.Ctrl.fixedNat (order I j) else 0 : ℕ) ≤
      ∑ j' ∈ Finset.range (Loop.rounds I),
        (if Loop.valid I j' then HasseCounting.Stack.Ctrl.fixedNat (order I j') else 0 : ℕ) :=
    Finset.single_le_sum (f := fun j' => if Loop.valid I j' then Ctrl.fixedNat (order I j') else 0)
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
  rw [ite_eq_left hv] at h3
  unfold order at h1 h3
  exact le_trans h1 (h3.trans (Ctrl.terms_eq I).le)

/-! ### The points stage from an evaluation stage and the Lagrange stage -/

/-- A scratch stack is not the output. -/
theorem EvalStage.out_ne_scratch (e : EvalStage K r ρ l Wd Out) {A : K} (hA : A ∈ e.scratch) :
    A ≠ Out := fun e' => (List.nodup_cons.mp (List.nodup_cons.mp e.nodup).2).1 (e' ▸ hA)

/-- A scratch stack is not the bit length. -/
theorem EvalStage.wd_ne_scratch (e : EvalStage K r ρ l Wd Out) {A : K} (hA : A ∈ e.scratch) :
    A ≠ Wd := fun e' => (List.nodup_cons.mp e.nodup).1 (List.mem_cons_of_mem _ (e' ▸ hA))

/-- The Lagrange stage's stacks are off the bit length and the output. -/
theorem EvalStage.lag_ne (e : EvalStage K r ρ l Wd Out) : (∀ x, l x ≠ Wd) ∧ ∀ x, l x ≠ Out :=
  ⟨fun x => e.wd_ne_scratch (e.lag_mem x), fun x => e.out_ne_scratch (e.lag_mem x)⟩

/-- The scratch stacks are empty in the store of the round. -/
theorem EvalStage.staged_scratch (e : EvalStage K r ρ l Wd Out) (I : Input) (j : ℕ) (b : Store K)
    (hb : ∀ A ∈ e.scratch, b A = []) :
    ∀ A ∈ e.scratch, Cons.staged r I j Wd (interpWidth I.n) b A = [] := by
  intro A hA
  rw [staged_other I j Wd A (interpWidth I.n) b
    (e.ne_r A (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hA)))
    (fun e' => e.wd_ne_scratch hA e')]
  exact hb A hA

/-- Identify the value separately so the sign passes can use the same equation. -/
theorem EvalStage.recovery (e : EvalStage K r ρ l Wd Out) (I : Input) (j : ℕ) :
    lagrange (e.points I) (e.nums I j) (e.den I j) (e.count I) =
      ((Cons.interpNat (order I j) : ℕ) : ℚ) :=
    (lagrange_recover (N := Fintype.card (Vertex I)) (p := roundP I j) (k := e.count I)
      (t := e.points I) (fun i hi i' hi' h => e.hinj I i i' hi hi' h) (e.hval I j)
      (fun i hi => by exact_mod_cast e.hpos I i hi) (e.himage I j)).trans
      (Cons.interpNat_eq (order I j)).symm

noncomputable def EvalStage.reconstruction (e : EvalStage K r ρ l Wd Out) (I : Input) (j : ℕ) :=
  let k := e.count I
  lagrangeTicks k (e.pwidth I) (interpWidth I.n)
    (decide (lagAccN (e.points I) (e.nums I j) (e.den I j) k k < 0))
    (decide (lagAccD (e.points I) (e.nums I j) (e.den I j) k k < 0))

/-- Retain the store at the boundary and the exact duration after it. -/
theorem pointsOf_split (e : EvalStage K r ρ l Wd Out) (I : Input) (j : ℕ)
    (hj : j < Loop.rounds I) (hv : Loop.valid I j = true) (b : Store K)
    (hb : ∀ A ∈ e.scratch, b A = []) (hOut : b Out = []) :
    ∃ s, Evaluated r ρ l I j Wd Out (interpWidth I.n) b (e.points I) (e.nums I j)
        (e.den I j) (e.count I) (e.pwidth I) s ∧
      RunsLE e.flow (gridded r ρ I j Wd (interpWidth I.n) b) s (e.cost I) ∧
      FinalDrain (l Lagrange.Reg.kn) (e.count I) (lagrangeFlow l Wd Out) s
        ((Cons.staged r I j Wd (interpWidth I.n) b)
          [Out ↦ enc (interpWidth I.n) (Cons.interpNat (order I j))]) (e.reconstruction I j) := by
  have hWp : 1 ≤ e.pwidth I := le_trans (interpWidth_pos I.n) (e.hwidth I)
  have hw : interpWidth I.n ≤ e.pwidth I := e.hwidth I
  obtain ⟨A, G, β, g, hA, hdenA, hG1, hβ, hg, hWp'⟩ := e.magnitudes I j
  have hval := e.recovery I j
  have hv0 : 0 ≤ ((Cons.interpNat (order I j) : ℕ) : ℤ) := Nat.cast_nonneg _
  have hvw : ((Cons.interpNat (order I j) : ℕ) : ℤ) < 2 ^ interpWidth I.n :=
    Nat.cast_lt.2 (lt_of_le_of_lt (interpNat_le_count I j hj hv) (interpWidth_count I))
  obtain ⟨hWd', hOut'⟩ := EvalStage.lag_ne e
  -- the two stages
  obtain ⟨s, hev, h1⟩ := e.runs I j hj hv b hb hOut
  have h2 := lagrangeFlow_runs_of l e.lag_inj hWp hw hval (e.hden I j) (k := e.count I)
    (t := e.points I) (fun i hi i' hi' h => e.hinj I i i' hi hi' h) hv0 hvw
    (fun i hi => (hA i hi).1) hdenA (fun i hi => (hA i hi).2) hG1 hβ hg hWp' hWd' hOut'
    hev.cnt hev.tab hev.den hev.pw hev.lag hev.wd hev.out
  refine ⟨s, hev, h1, h2.congr ?_ rfl⟩
  funext A
  have hscr := EvalStage.staged_scratch e I j b hb
  -- the end store away from the output and the Lagrange stage's input stacks
  have hend : ∀ B : K, (∀ x, l x ≠ B) → B ≠ Out →
      (s[l HasseCounting.Stack.Lagrange.Reg.cnt ↦ []][l HasseCounting.Stack.Lagrange.Reg.tab ↦ []]
        [l HasseCounting.Stack.Lagrange.Reg.den ↦ []][l HasseCounting.Stack.Lagrange.Reg.pw ↦ []]
        [Out ↦ enc (interpWidth I.n) ((Cons.interpNat (order I j) : ℕ) : ℤ)]) B = s B := by
    intro B hB hB'
    have h1 : B ≠ l HasseCounting.Stack.Lagrange.Reg.cnt := fun e' => hB _ e'.symm
    have h2 : B ≠ l HasseCounting.Stack.Lagrange.Reg.tab := fun e' => hB _ e'.symm
    have h3 : B ≠ l HasseCounting.Stack.Lagrange.Reg.den := fun e' => hB _ e'.symm
    have h4 : B ≠ l HasseCounting.Stack.Lagrange.Reg.pw := fun e' => hB _ e'.symm
    simp only [Function.update_apply, h1, h2, h3, h4, hB', ite_false]
  -- the end store on the Lagrange stage's other stacks
  have hlagEnd : ∀ x : Lagrange.Reg, x ∉ HasseCounting.Stack.Lagrange.Reg.input → l x ≠ Out →
      (s[l HasseCounting.Stack.Lagrange.Reg.cnt ↦ []][l HasseCounting.Stack.Lagrange.Reg.tab ↦ []]
        [l HasseCounting.Stack.Lagrange.Reg.den ↦ []][l HasseCounting.Stack.Lagrange.Reg.pw ↦ []]
        [Out ↦ enc (interpWidth I.n) ((Cons.interpNat (order I j) : ℕ) : ℤ)]) (l x) = s (l x) := by
    intro x hx hO
    simp only [HasseCounting.Stack.Lagrange.Reg.input, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hx
    obtain ⟨h1, h2, h3, h4⟩ := hx
    simp only [Function.update_apply, e.lag_inj.ne h1, e.lag_inj.ne h2, e.lag_inj.ne h3,
      e.lag_inj.ne h4, hO, ite_false]
  -- the target store away from the output
  have htarget : ∀ B : K, B ≠ Out →
      (Cons.staged r I j Wd (interpWidth I.n) b)
        [Out ↦ enc (interpWidth I.n) (Cons.interpNat (order I j))] B =
      Cons.staged r I j Wd (interpWidth I.n) b B := by
    intro B hB
    simp only [Function.update_apply, hB, ite_false]
  by_cases hout : A = Out
  · subst hout
    have hO : ∀ x : Lagrange.Reg, A ≠ l x := fun x e' => hOut' x e'.symm
    simp only [Function.update_self]
  by_cases hwd : A = Wd
  · subst hwd
    rw [hend A hWd' hout, hev.wd, htarget A hout,
      staged_wd r I j A (interpWidth I.n) b (fun x => e.ne_r A (by simp) x)]
  by_cases hlag : ∃ x, l x = A
  · obtain ⟨x, rfl⟩ := hlag
    rw [htarget (l x) hout, hscr _ (e.lag_mem x)]
    by_cases hx : x ∈ HasseCounting.Stack.Lagrange.Reg.input
    · have hc : x = HasseCounting.Stack.Lagrange.Reg.cnt ∨
          x = HasseCounting.Stack.Lagrange.Reg.tab ∨ x = HasseCounting.Stack.Lagrange.Reg.den ∨
          x = HasseCounting.Stack.Lagrange.Reg.pw := by
        simpa [HasseCounting.Stack.Lagrange.Reg.input] using hx
      have hne : ∀ y : Lagrange.Reg, x ≠ y → l x ≠ l y := fun y h => e.lag_inj.ne h
      rcases hc with rfl | rfl | rfl | rfl
      · simp only [Function.update_self, Function.update_apply, hout,
          hne HasseCounting.Stack.Lagrange.Reg.tab (by decide),
          hne HasseCounting.Stack.Lagrange.Reg.den (by decide),
          hne HasseCounting.Stack.Lagrange.Reg.pw (by decide), ite_false]
      · simp only [Function.update_self, Function.update_apply, hout,
          hne HasseCounting.Stack.Lagrange.Reg.den (by decide),
          hne HasseCounting.Stack.Lagrange.Reg.pw (by decide), ite_false]
      · simp only [Function.update_self, Function.update_apply, hout,
          hne HasseCounting.Stack.Lagrange.Reg.pw (by decide), ite_false]
      · simp only [Function.update_self, Function.update_apply, hout, ite_false]
    · rw [hlagEnd x hx hout, hev.lag x hx]
  by_cases hrho : ∃ x, ρ x = A
  · obtain ⟨x, rfl⟩ := hrho
    by_cases hx : x ∈ [Layout.Reg.H, Layout.Reg.Nv]
    · have hdisj : ∀ y, l y ≠ ρ x := fun y => e.lag_disj y x
      have hgrid : ∀ y : Layout.Reg, y ∉ [Layout.Reg.H, Layout.Reg.Nv] → ρ y ≠ ρ x :=
        fun y hy e' => hy (by rw [e.mounts.inj e']; exact hx)
      have hx' : x = Layout.Reg.H ∨ x = Layout.Reg.Nv := by
        simpa only [List.mem_cons, List.not_mem_nil, or_false] using hx
      have hW : ρ x ≠ Wd := by
        rcases hx' with rfl | rfl
        · rw [e.mounts.core]
          exact e.ne_r Wd (by simp) .size
        · rw [e.mounts.labels]
          exact e.ne_r Wd (by simp) .width
      have hO : ρ x ≠ Out := by
        rcases hx' with rfl | rfl
        · rw [e.mounts.core]
          exact e.ne_r Out (by simp) .size
        · rw [e.mounts.labels]
          exact e.ne_r Out (by simp) .width
      rw [hend (ρ x) hdisj hO, hev.other (ρ x) hdisj hgrid hW hO, htarget (ρ x) hO,
        gridded_other ρ I j Wd (interpWidth I.n) b (fun y hy e' =>
          gridRegs_not_loop (by rw [e.mounts.inj e']; exact hx) hy)]
    · have hO : ρ x ≠ Out := e.out_ne_scratch (e.mounts.other x hx)
      rw [htarget (ρ x) hO, hscr _ (e.mounts.other x hx),
        hend (ρ x) (fun y => e.lag_disj y x) hO, hev.grid x hx]
  · -- every other stack is as the grid stage left it
    have hnl : ∀ x, l x ≠ A := fun x e' => hlag ⟨x, e'⟩
    have hng : ∀ x : Layout.Reg, x ∉ [Layout.Reg.H, Layout.Reg.Nv] → ρ x ≠ A :=
      fun x hx e' => hrho ⟨x, e'⟩
    rw [hend A hnl hout, hev.other A hnl hng hwd hout, htarget A hout,
      gridded_other ρ I j Wd (interpWidth I.n) b (fun x hx => hng x (gridRegs_mem x hx))]

/-- The flows of an evaluation stage and of the Lagrange stage, in sequence, run from the
grid store of a round to the word of the interpolation value, within the sum of the costs. -/
theorem pointsOf_clock (e : EvalStage K r ρ l Wd Out) (I : Input) (j : ℕ)
    (hj : j < Loop.rounds I) (hv : Loop.valid I j = true) (b : Store K)
    (hb : ∀ A ∈ e.scratch, b A = []) (hOut : b Out = []) :
    ∃ u, 4 * (e.count I)^2 * (e.pwidth I)^2 ≤ u ∧
      u ≤ e.cost I + lagrangeCost (e.count I) (e.pwidth I) (interpWidth I.n) ∧
    Runs (.seq e.flow (lagrangeFlow l Wd Out))
      (gridded r ρ I j Wd (interpWidth I.n) b)
      ((Cons.staged r I j Wd (interpWidth I.n) b)
        [Out ↦ enc (interpWidth I.n) (Cons.interpNat (order I j))]) u := by
  obtain ⟨_, _, ⟨u, hu, prefixRun⟩, post⟩ := pointsOf_split e I j hj hv b hb hOut
  have hWp := (interpWidth_pos I.n).trans (e.hwidth I)
  simp only [EvalStage.reconstruction] at post
  refine ⟨_, ?_, ?_, prefixRun.seq post.run⟩
  · exact (lagrangeTicks_lower _ _ _ _ _).trans (Nat.le_add_left _ _)
  · exact Nat.add_le_add hu (lagrangeTicks_le _ _ _ _ _ hWp)

theorem pointsOf_runs (e : EvalStage K r ρ l Wd Out) (I : Input) (j : ℕ)
    (hj : j < Loop.rounds I) (hv : Loop.valid I j = true) (b : Store K)
    (hb : ∀ A ∈ e.scratch, b A = []) (hOut : b Out = []) :
    RunsLE (.seq e.flow (lagrangeFlow l Wd Out))
      (gridded r ρ I j Wd (interpWidth I.n) b)
      ((Cons.staged r I j Wd (interpWidth I.n) b)
        [Out ↦ enc (interpWidth I.n) (Cons.interpNat (order I j))])
      (e.cost I + lagrangeCost (e.count I) (e.pwidth I)
        (interpWidth I.n)) := by
  obtain ⟨t, _, upper, run⟩ := pointsOf_clock e I j hj hv b hb hOut
  exact ⟨t, upper, run⟩

/-- There is a points stage from an evaluation stage and the Lagrange stage: its flow is the
evaluation followed by the Lagrange stage, its scratch stacks are the evaluation's, and its
cost bound adds the Lagrange stage's. -/
def pointOf (e : EvalStage K r ρ l Wd Out) : PointStage K r ρ Wd Out interpWidth where
  flow := .seq e.flow (lagrangeFlow l Wd Out)
  cost I := e.cost I + lagrangeCost (e.count I) (e.pwidth I)
    (interpWidth I.n)
  scratch := e.scratch
  nodup := e.nodup
  ne_r := e.ne_r
  mounts := e.mounts
  runs I j hj hv b hb hOut := pointsOf_runs e I j hj hv b hb hOut

/-! ### The pair width and the count grow with the input

The pair width of an evaluation stage is at least the bit length `n²+2` of the interpolation
stage, and antichains have a cover of size zero on any number of labels. So no function of
the cover bound alone bounds the pair width; the bounds of a bounded evaluation stage below
are a function of the cover bound times a power of the input length and one. -/

/-- An antichain on `n` labels. -/
def antichain (n : ℕ) : Input where
  n := n
  ltTable _ _ := false
  irrefl _ := rfl
  trans h _ := h

/-- An antichain has a cover of size zero. -/
theorem antichain_cover (n : ℕ) : hasCoverAtMost (antichain n) 0 :=
  ⟨∅, fun _ _ h => absurd h.1 (by simp [antichain]), le_rfl⟩

/-- No function of the cover bound alone bounds the pair width of an evaluation stage. -/
theorem EvalStage.pwidth_unbounded (e : EvalStage K r ρ l Wd Out) (f : ℕ → ℕ) :
    ¬ ∀ (I : Input) (k : ℕ), hasCoverAtMost I k → e.pwidth I ≤ f k := by
  intro h
  have h1 := h (antichain (f 0)) 0 (antichain_cover _)
  have h2 := e.hwidth (antichain (f 0))
  have h3 : interpWidth (antichain (f 0)).n = f 0 * f 0 + 2 := rfl
  have h4 : f 0 ≤ f 0 * f 0 := Nat.le_mul_self _
  omega

/-! ### The headline from a bounded evaluation stage -/

/-- A **bounded evaluation stage**: an evaluation stage whose count of retained points,
width of the pairs and costs of the rounds are bounded by primitive-recursive functions of
the cover bound times one power of the input length and one. -/
structure EvalStageBounded (K : Type) [DecidableEq K] (r : Loop.Reg → K) (ρ : Layout.Reg → K)
    (l : Lag K) (Wd Out : K) : Type 1 where
  /-- The evaluation stage. -/
  stage : EvalStage K r ρ l Wd Out
  /-- A bound on the count of the retained points. -/
  bcount : ℕ → ℕ
  /-- A bound on the width of the pairs. -/
  bpwidth : ℕ → ℕ
  /-- A bound on the costs of the rounds. -/
  bcost : ℕ → ℕ
  /-- The exponent of the input length and one in the bounds. -/
  exponent : ℕ
  /-- The bounds are primitive-recursive. -/
  primrec : Nat.Primrec bcount ∧ Nat.Primrec bpwidth ∧ Nat.Primrec bcost
  /-- The count of the retained points is below its bound. -/
  hcount : ∀ (I : Input) (k : ℕ), hasCoverAtMost I k →
    stage.count I ≤ bcount k * ((encodeInput I).length + 1)^exponent
  /-- The width of the pairs is below its bound. -/
  hpwidth : ∀ (I : Input) (k : ℕ), hasCoverAtMost I k →
    stage.pwidth I ≤ bpwidth k * ((encodeInput I).length + 1)^exponent
  /-- The rounds cost at most their bound times the power of the input length and one. -/
  hcost : ∀ (I : Input) (k : ℕ), hasCoverAtMost I k →
    stage.cost I ≤ bcost k * ((encodeInput I).length + 1)^exponent

/-- The Lagrange stage of a bounded evaluation stage within the factor of the cover bound
times the fifth power of the bound's power of the input length and one. -/
theorem EvalStageBounded.lagrange_le (b : EvalStageBounded K r ρ l Wd Out) (I : Input) (k : ℕ)
    (hk : hasCoverAtMost I k) :
    lagrangeCost (b.stage.count I) (b.stage.pwidth I) (interpWidth I.n) ≤
      2^12 * (b.bcount k + 1)^3 * (b.bpwidth k + 1)^2 *
        ((encodeInput I).length + 1)^(5 * b.exponent) := by
  set P := ((encodeInput I).length + 1)^b.exponent with hP
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hWp : 1 ≤ b.stage.pwidth I := le_trans (interpWidth_pos I.n) (b.stage.hwidth I)
  have h2 := lagrangeCost_bound (b.stage.count I) (b.stage.pwidth I) (interpWidth I.n) hWp
    (b.stage.hwidth I)
  have hc : b.stage.count I + 1 ≤ (b.bcount k + 1) * P := by
    have := b.hcount I k hk; nlinarith
  have hw : b.stage.pwidth I + 1 ≤ (b.bpwidth k + 1) * P := by
    have := b.hpwidth I k hk; nlinarith
  have h3 : (b.stage.count I + 1)^3 ≤ ((b.bcount k + 1) * P)^3 := Nat.pow_le_pow_left hc 3
  have h4 : (b.stage.pwidth I + 1)^2 ≤ ((b.bpwidth k + 1) * P)^2 := Nat.pow_le_pow_left hw 2
  have h5 : ((encodeInput I).length + 1)^(5 * b.exponent) = P^5 := by
    rw [hP, ← pow_mul, Nat.mul_comm]
  rw [h5]
  calc lagrangeCost (b.stage.count I) (b.stage.pwidth I) (interpWidth I.n)
      ≤ 2^12 * (b.stage.count I + 1)^3 * (b.stage.pwidth I + 1)^2 := h2
    _ ≤ 2^12 * ((b.bcount k + 1) * P)^3 * ((b.bpwidth k + 1) * P)^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h4
    _ = 2^12 * (b.bcount k + 1)^3 * (b.bpwidth k + 1)^2 * P^5 := by ring

/-- The headline theorem from a bounded evaluation stage: the points stage it forms with the
Lagrange stage costs at most `(bcost k + 2^12 (bcount k + 1)^3 (bpwidth k + 1)^2) (L+1)^(5e)`
transitions in a round, a primitive-recursive factor by `lagrangeCost_bound`. -/
theorem headline_of_eval {K : Type} [Fintype K] [DecidableEq K] {r : Loop.Reg → Port K} {ρ : Layout.Reg → Port K}
    {l : Lag (Port K)} {Wd Out : Port K} (b : EvalStageBounded (Port K) r ρ l Wd Out)
    (u : Arith.Wiring (Port K)) (X W2 N N' One Cn T' T'' : Port K)
    (hnd' : (r .census :: X :: Wd :: W2 :: N :: N' :: One :: Cn :: Out :: T' :: T'' :: u.list).Nodup)
    (hsub' : ∀ A ∈ X :: W2 :: N :: N' :: One :: Cn :: T' :: T'' :: u.list, A ∈ b.stage.scratch)
    (W' Acc T : Port K)
    (hr : Function.Injective r) (hw : r .width = .size) (ht : r .table = .source)
    (hwork : ∀ A ∈ Wd :: Out :: W' :: Acc :: b.stage.scratch, ∃ a, A = Port.work a)
    (hne : ∀ A ∈ Wd :: Out :: W' :: Acc :: b.stage.scratch, ∀ y, r y ≠ A)
    (hnd : (Wd :: W' :: Out :: Acc :: T :: u.list).Nodup)
    (hAs : Acc ∉ Wd :: Out :: b.stage.scratch)
    (hsub : ∀ A ∈ T :: u.list, A ∈ b.stage.scratch) :
    HasseVertexCoverFPT.HasseCoverCountingFPT := by
  obtain ⟨hpc, hpw, hcs⟩ := b.primrec
  refine headline_of_points (pointOf b.stage) u X W2 N N' One Cn T' T'' hnd' hsub' W' Acc T hr hw ht
    hwork hne hnd hAs hsub
    (fun k => b.bcost k + 2^12 * (b.bcount k + 1)^3 * (b.bpwidth k + 1)^2) (5 * b.exponent) ?_ ?_
  · exact HasseCounting.plus hcs
      (HasseCounting.times
        (HasseCounting.times (Nat.Primrec.const (2^12))
          (HasseCounting.power (HasseCounting.plus hpc (Nat.Primrec.const 1)) (Nat.Primrec.const 3)))
        (HasseCounting.power (HasseCounting.plus hpw (Nat.Primrec.const 1)) (Nat.Primrec.const 2)))
  · intro I k hk
    have h2 := b.lagrange_le I k hk
    have hL : ((encodeInput I).length + 1)^b.exponent ≤
        ((encodeInput I).length + 1)^(5 * b.exponent) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    show b.stage.cost I + lagrangeCost (b.stage.count I) (b.stage.pwidth I) (interpWidth I.n) ≤ _
    rw [Nat.add_mul]
    exact Nat.add_le_add ((b.hcost I k hk).trans (Nat.mul_le_mul_left _ hL)) h2

end HasseCounting.Stack.Points
