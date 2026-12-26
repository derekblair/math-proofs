import HasseEvaluation

/-! The point reader of an evaluation stage. The grid stage leaves the membership bits of the
grid points `1, …, G` on one stack, the last point on top, and the number `G` of grid points
in unary on another. The reader pops the bits from the top. It keeps the number of the
current point as the unary number on the second stack and drops one cell of it after every
bit. When a bit is set it prepends the current point to a unary list of points and adds one
cell to a unary count. It leaves the retained points in increasing order as a unary list and
their number in unary, and empties both of the grid's stacks.

The retained points of a bit function `f` below `G` are `kept f G`, the numbers `j+1` with
`j < G` and `f j`, in increasing order. They are distinct and positive, and when `f j` tells
whether `j+1` lies in a set `S` of rationals inside `{1, …, G}`, they enumerate `S`
(`kept_image`). For the grid of a core order, `S` is the evaluator's grid
(`kept_grid`): these are the `hinj`, `hpos` and `himage` obligations of an evaluation
stage, from the bits that the grid stage leaves. -/
namespace HasseCounting.Stack.Reader

open HasseVertexCoverFPT CoMoMRecursiveEvaluator CoMoMGenericMinors

variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-! ### The retained points -/

/-- The retained points of the bit function `f` below `G`: the numbers `j+1` for `j < G`
with `f j`, in increasing order. -/
def kept (f : ℕ → Bool) (G : ℕ) : List ℕ := ((List.range G).filter f).map (· + 1)

/-- The bits of the points `1, …, G`, the last point on top. -/
def bits (f : ℕ → Bool) (G : ℕ) : List Bool := ((List.range G).map f).reverse

@[simp] theorem kept_zero (f : ℕ → Bool) : kept f 0 = [] := rfl

theorem kept_succ (f : ℕ → Bool) (G : ℕ) :
    kept f (G+1) = kept f G ++ (if f G then [G+1] else []) := by
  unfold kept
  rw [List.range_succ, List.filter_append]
  by_cases h : f G <;> simp [h]

theorem bits_succ (f : ℕ → Bool) (G : ℕ) : bits f (G+1) = f G :: bits f G := by
  simp [bits, List.range_succ]

theorem mem_kept {f : ℕ → Bool} {G p : ℕ} : p ∈ kept f G ↔ ∃ j < G, f j = true ∧ p = j+1 := by
  simp only [kept, List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨j, ⟨hj, hf⟩, rfl⟩
    exact ⟨j, hj, hf, rfl⟩
  · rintro ⟨j, hj, hf, rfl⟩
    exact ⟨j, ⟨hj, hf⟩, rfl⟩

/-- The retained points are positive. -/
theorem kept_pos {f : ℕ → Bool} {G p : ℕ} (h : p ∈ kept f G) : 0 < p := by
  obtain ⟨j, -, -, rfl⟩ := mem_kept.mp h
  exact Nat.succ_pos j

/-- The retained points are distinct. -/
theorem kept_nodup (f : ℕ → Bool) (G : ℕ) : (kept f G).Nodup :=
  ((List.nodup_range).filter f).map (fun _ _ h => Nat.succ_injective h)

/-- The `i`-th retained point, numbered below the count. -/
def point (f : ℕ → Bool) (G i : ℕ) : ℕ := (kept f G).getD i 0

/-- Distinct numbers below the count name distinct points. -/
theorem point_inj {f : ℕ → Bool} {G i i' : ℕ} (hi : i < (kept f G).length)
    (hi' : i' < (kept f G).length) (h : point f G i = point f G i') : i = i' := by
  unfold point at h
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at h
  exact (List.Nodup.getElem_inj_iff (kept_nodup f G)).mp h

/-- The points are positive. -/
theorem point_pos {f : ℕ → Bool} {G i : ℕ} (hi : i < (kept f G).length) : 0 < point f G i := by
  unfold point
  rw [List.getD_eq_getElem _ _ hi]
  exact kept_pos (List.getElem_mem hi)

/-- When `f j` tells whether `j+1` lies in a set `S` of rationals inside `{1, …, G}`, the
retained points enumerate `S`. -/
theorem kept_image {f : ℕ → Bool} {G : ℕ} {S : Finset ℚ}
    (hS : ∀ t ∈ S, ∃ j < G, t = (j : ℚ) + 1) (hf : ∀ j < G, f j = decide ((j : ℚ) + 1 ∈ S)) :
    (Finset.range (kept f G).length).image (fun i => (point f G i : ℚ)) = S := by
  ext t
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hm : point f G i ∈ kept f G := by
      unfold point
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    obtain ⟨j, hj, hfj, hp⟩ := mem_kept.mp hm
    rw [hf j hj, decide_eq_true_eq] at hfj
    rw [hp]
    push_cast
    exact hfj
  · intro ht
    obtain ⟨j, hj, rfl⟩ := hS t ht
    have hm : j+1 ∈ kept f G := mem_kept.mpr ⟨j, hj, by rw [hf j hj]; exact decide_eq_true ht, rfl⟩
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
    refine ⟨i, hi, ?_⟩
    unfold point
    rw [List.getD_eq_getElem _ _ hi, he]
    push_cast
    rfl

/-- There are at most `G` retained points. -/
theorem kept_length_le (f : ℕ → Bool) (G : ℕ) : (kept f G).length ≤ G := by
  unfold kept
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans_eq List.length_range

/-! ### The grid of a core order -/

section Grid

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The membership bit of the grid point `j+1` of a core order, as the grid stage leaves it. -/
noncomputable def gridBit (c : List V) (N : ℕ) (j : ℕ) : Bool :=
  decide (((j : ℚ)+1) ∈ Exec.grid (HasseCounting.matrix (Exec.accept c))
    (integerMatrix (fun i : Slot c => i.val) (Exec.exponent (types c.length))) N)

omit [Fintype V] [DecidableEq V] in
/-- The membership bits on the grid stage's stack are the bits of `gridBit`. -/
theorem mask_bits (c : List V) (N : ℕ) :
    ((List.range (Layout.points c.length N)).map fun j : ℕ =>
      decide (((j : ℚ)+1) ∈ Exec.grid (HasseCounting.matrix (Exec.accept c))
        (integerMatrix (fun i : Slot c => i.val) (Exec.exponent (types c.length))) N)).reverse =
      bits (gridBit c N) (Layout.points c.length N) := rfl

omit [Fintype V] [DecidableEq V] in
/-- The grid of a core order lies inside the first `points` positive integers. -/
theorem grid_sub (c : List V) (N : ℕ) :
    ∀ t ∈ Exec.grid (HasseCounting.matrix (Exec.accept c))
        (integerMatrix (fun i : Slot c => i.val) (Exec.exponent (types c.length))) N,
      ∃ j < Layout.points c.length N, t = (j : ℚ) + 1 := by
  intro t ht
  have h := (Finset.mem_filter.mp ht).1
  simp only [ExactPerturbation.grid, Finset.mem_image, Finset.mem_range] at h
  obtain ⟨j, hj, rfl⟩ := h
  refine ⟨j, ?_, rfl⟩
  have hc : Fintype.card (Slot c) = 2*c.length+2 := Fintype.card_fin _
  simpa [Layout.points, hc] using hj

omit [Fintype V] [DecidableEq V] in
/-- The retained points of the grid stage's bits enumerate the grid of the core order. -/
theorem kept_grid (c : List V) (N : ℕ) :
    (Finset.range (kept (gridBit c N) (Layout.points c.length N)).length).image
        (fun i => (point (gridBit c N) (Layout.points c.length N) i : ℚ)) =
      Exec.grid (HasseCounting.matrix (Exec.accept c))
        (integerMatrix (fun i : Slot c => i.val) (Exec.exponent (types c.length))) N :=
  kept_image (grid_sub c N) (fun _ _ => rfl)

end Grid

/-! ### The number of retained points -/

/-- The factor of the cover bound in the bound on the number of retained points. -/
def countFactor (k : ℕ) : ℕ := 2^(2^4*(2*k+1)^2)

theorem countFactor_primitive : Nat.Primrec countFactor :=
  HasseCounting.power (Nat.Primrec.const 2)
    (HasseCounting.times (Nat.Primrec.const (2^4))
      (HasseCounting.power (HasseCounting.plus (HasseCounting.times (Nat.Primrec.const 2)
        Nat.Primrec.id) (Nat.Primrec.const 1)) (Nat.Primrec.const 2)))

/-- For a core of at most `2k` entries, the number of retained grid points is at most
`countFactor k` times the input length and one. -/
theorem kept_bound (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) (f : ℕ → Bool) :
    (kept f (Layout.points (Exec.core I).length I.n)).length ≤
      countFactor k * ((encodeInput I).length + 1) := by
  have hl : (Exec.core I).length = (chosen I).card := by
    rw [(Exec.core_perm I).length_eq, Finset.length_toList]
  have hh : (Exec.core I).length ≤ 2*k := hl ▸ chosen_le hk
  set h := (Exec.core I).length with hhdef
  have he : Points.pointsExp h ≤ 2^4*(2*k+1)^2 := by
    unfold Points.pointsExp types
    nlinarith
  have hL : I.n + 1 ≤ (encodeInput I).length + 1 := by
    rw [HasseVertexCoverFPT.input_length]
    omega
  calc (kept f (Layout.points h I.n)).length
      ≤ Layout.points h I.n + 1 := (kept_length_le _ _).trans (Nat.le_succ _)
    _ ≤ 2^(Points.pointsExp h) * (I.n+1) := Points.points_two_pow h I.n
    _ ≤ countFactor k * ((encodeInput I).length + 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he) hL

/-! ### The reader on stacks -/

/-- Pop one membership bit onto the flag stack; fail when the bits are exhausted. -/
def bitCode (Mask F : K) : Code K Bool := .take Mask fun
  | some b => .put F b (.jump true)
  | none => .jump false

/-- Pop the flag and branch on it. -/
def flagCode (F : K) : Code K Bool := .take F fun
  | some true => .jump true
  | _ => .jump false

/-- Prepend the current point to the list of points and count it. -/
def keep (G P C T : K) : Flow K :=
  .seq (put P false) (.seq (copyAll G P T) (put C true))

/-- The point reader: for every bit, from the last point to the first, keep the current
point when the bit is set, then step the current point down by one. -/
def reader (Mask G F P C T : K) : Flow K :=
  .loop (bitCode Mask F) (.seq (.test (flagCode F) (keep G P C T) .nop) (drop G))

/-- A bound on the transitions of the reader on `G` bits. -/
def readerCost (G : ℕ) : ℕ := G*(2*G+10)+1

/-- Three transitions per bit and one final test. Keeping point t adds
a unary copy and two pushes. -/
def readerTicks (G : ℕ) (ts : List ℕ) : ℕ :=
  3*G + 1 + (2*ts.sum + 4*ts.length)

/-- The reader on the bits of `f` below `G`, with the current point `G`, leaves the retained
points prepended to the list of points and their number added to the count, and empties the
bits and the current point. -/
theorem reader_exact {Mask G F P C T : K} (h : [Mask, G, F, P, C, T].Nodup) (f : ℕ → Bool) :
    ∀ (m : ℕ) (s : Store K), s Mask = bits f m → s G = unary m → s F = [] → s T = [] →
      Runs (reader Mask G F P C T) s
        (s[Mask ↦ []][G ↦ []][P ↦ ulist (kept f m) ++ s P]
          [C ↦ unary (kept f m).length ++ s C]) (readerTicks m (kept f m)) := by
  nodup_ne h
  intro m
  induction m with
  | zero =>
    intro s hM hG hF hT
    refine (Runs.exit (c := bitCode Mask F)
      (p := .seq (.test (flagCode F) (keep G P C T) .nop) (drop G)) (s := s) (t := s) ?_).congr
      ?_ (by simp [readerTicks])
    · simp only [bitCode, execute, hM, bits, List.range_zero, List.map_nil, List.reverse_nil,
        List.head?_nil, List.tail_nil]
      congr 1
      funext k
      simp only [Function.update_apply]
      split_ifs with hk
      · rw [hk, hM]; rfl
      · rfl
    · funext k
      simp only [Function.update_apply, kept_zero, ulist, List.nil_append, List.length_nil,
        unary_zero]
      split_ifs with h1 h2 h3 h4 <;> subst_vars <;> simp_all [bits]
  | succ m ih =>
    intro s hM hG hF hT
    rw [bits_succ] at hM
    -- the test pops the bit of the point `m+1` onto the flag
    set s1 := s[Mask ↦ bits f m][F ↦ [f m]] with hs1
    have e1 : execute (bitCode Mask F) s = (some true, s1) := by
      simp only [bitCode, execute, hM, List.head?_cons, List.tail_cons, hs1]
      congr 1
      funext k
      simp only [Function.update_apply]
      split_ifs <;> simp_all
    -- the body keeps the point when the bit is set and steps the current point down
    set s2 := s[Mask ↦ bits f m][G ↦ unary m]
      [P ↦ ulist (if f m then [m+1] else []) ++ s P]
      [C ↦ unary (if f m then 1 else 0) ++ s C] with hs2
    have hbody : Runs (.seq (.test (flagCode F) (keep G P C T) .nop) (drop G)) s1 s2
        (2 + if f m then 2*(m+1)+4 else 0) := by
      have hd : ∀ t : Store K, t G = unary (m+1) → Runs (drop G) t (t[G ↦ unary m]) 1 := by
        intro t ht
        refine (drop_runs G t).congr ?_ rfl
        rw [ht]
        rfl
      by_cases hf : f m = true
      · -- keep the point `m+1`
        set s1' := s1[F ↦ []] with hs1'
        have ef : execute (flagCode F) s1 = (some true, s1') := by
          simp only [flagCode, execute, hs1, Function.update_self, hf, List.head?_cons,
            List.tail_cons, hs1']
        have hk : Runs (keep G P C T) s1'
            (s1'[P ↦ unary (m+1) ++ false :: s P][C ↦ true :: s C]) (2*(m+1)+4) := by
          have g1 := put_runs P false s1'
          have g2 := copyAll_runs (X := G) (Y := P) (T := T) (s := s1'[P ↦ false :: s1' P])
            (by assumption) (by assumption) (by assumption)
            (by simp [*])
          have g3 := put_runs C true
            ((s1'[P ↦ false :: s1' P])[P ↦ ((s1'[P ↦ false :: s1' P]) G).reverse ++
              (s1'[P ↦ false :: s1' P]) P])
          refine (g1.seq (g2.seq g3)).congr ?_ ?_
          · funext k
            simp only [hs1', hs1, Function.update_apply]
            split_ifs <;> simp_all
          · simp [*]
            omega
        have g := Runs.seq (Runs.yes (q := .nop) ef hk) (hd _ (by simp [*]))
        refine g.congr ?_ (by simp only [hf, ite_true] <;> omega)
        funext k
        simp only [hs2, hs1', hs1, Function.update_apply, hf, ite_true, ulist, unary]
        split_ifs <;> simp_all
      · -- skip the point
        have hf' : f m = false := by simpa using hf
        set s1' := s1[F ↦ []] with hs1'
        have ef : execute (flagCode F) s1 = (some false, s1') := by
          simp only [flagCode, execute, hs1, Function.update_self, hf', List.head?_cons,
            List.tail_cons, hs1']
        have g := Runs.seq (Runs.no (p := keep G P C T) ef Runs.nop) (hd _ (by simp [*]))
        refine g.congr ?_ (by simp [hf'])
        funext k
        simp only [hs2, hs1', hs1, Function.update_apply, hf']
        split_ifs <;> simp_all
    -- the rest of the bits
    have hrest := ih s2 (by simp [*]) (by simp [*])
      (by simp [*]) (by simp [*])
    refine (Runs.again e1 hbody hrest).congr ?_ ?_
    · funext k
      simp only [hs2, Function.update_apply, kept_succ, ulist_append, List.length_append]
      split_ifs with h1 h2 h3 h4 <;> subst_vars <;>
        by_cases hf : f m <;> simp_all [unary_add, ulist, List.append_assoc]
    · simp only [readerTicks, kept_succ, List.sum_append, List.length_append]
      by_cases hf : f m <;> simp [hf] <;> omega

theorem readerTicks_le (f : ℕ → Bool) (m : ℕ) :
    readerTicks m (kept f m) ≤ readerCost m := by
  induction m with
  | zero => simp [readerTicks, readerCost]
  | succ m ih =>
    unfold readerTicks readerCost at ih ⊢
    simp only [kept_succ, List.sum_append, List.length_append]
    by_cases hf : f m <;> simp [hf] <;> nlinarith

theorem reader_runs {Mask G F P C T : K} (h : [Mask, G, F, P, C, T].Nodup) (f : ℕ → Bool) :
    ∀ (m : ℕ) (s : Store K), s Mask = bits f m → s G = unary m → s F = [] → s T = [] →
      RunsLE (reader Mask G F P C T) s
        (s[Mask ↦ []][G ↦ []][P ↦ ulist (kept f m) ++ s P]
          [C ↦ unary (kept f m).length ++ s C]) (readerCost m) := by
  intro m s hM hG hF hT
  exact (reader_exact h f m s hM hG hF hT).le (readerTicks_le f m)

/-- The reader's bound within the square of the number of points and one. -/
theorem readerCost_le (G : ℕ) : readerCost G ≤ 12 * (G+1)^2 := by
  unfold readerCost
  nlinarith

/-- For a core of at most `2k` entries, the reader on the grid's bits costs at most
`12 countFactor k²` times the square of the input length and one. -/
theorem readerCost_bound (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) :
    readerCost (Layout.points (Exec.core I).length I.n) ≤
      12 * countFactor k ^ 2 * ((encodeInput I).length + 1)^2 := by
  have hl : (Exec.core I).length = (chosen I).card := by
    rw [(Exec.core_perm I).length_eq, Finset.length_toList]
  have hh : (Exec.core I).length ≤ 2*k := hl ▸ chosen_le hk
  set h := (Exec.core I).length with hhdef
  have he : Points.pointsExp h ≤ 2^4*(2*k+1)^2 := by
    unfold Points.pointsExp types
    nlinarith
  have hL : I.n + 1 ≤ (encodeInput I).length + 1 := by
    rw [HasseVertexCoverFPT.input_length]
    omega
  have hG : Layout.points h I.n + 1 ≤ countFactor k * ((encodeInput I).length + 1) :=
    (Points.points_two_pow h I.n).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he) hL)
  calc readerCost (Layout.points h I.n) ≤ 12 * (Layout.points h I.n + 1)^2 := readerCost_le _
    _ ≤ 12 * (countFactor k * ((encodeInput I).length + 1))^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hG 2)
    _ = 12 * countFactor k ^ 2 * ((encodeInput I).length + 1)^2 := by ring

/-! ### The reader in a round -/

/-- In a round, the reader runs on the grid store of the round's core order: from the grid's
membership bits and its number of points it leaves the retained points of the round's grid
and their number on two stacks of its own, and empties the bits and the number of points. -/
theorem reader_round {r : Loop.Reg → K} {ρ : Layout.Reg → K} (hρ : Function.Injective ρ)
    (I : Input) (j : ℕ) (Wd : K) (w : ℕ) (b : Store K) {F P C T : K}
    (hnd : [ρ (.grid .Mask), ρ (.grid .G), F, P, C, T].Nodup)
    (hF : Points.gridded r ρ I j Wd w b F = []) (hT : Points.gridded r ρ I j Wd w b T = []) :
    RunsLE (reader (ρ (.grid .Mask)) (ρ (.grid .G)) F P C T) (Points.gridded r ρ I j Wd w b)
      ((Points.gridded r ρ I j Wd w b)[ρ (.grid .Mask) ↦ []][ρ (.grid .G) ↦ []]
        [P ↦ ulist (kept (gridBit (Points.order I j) (Fintype.card (Vertex I)))
          (Layout.points (Points.order I j).length (Fintype.card (Vertex I)))) ++
            Points.gridded r ρ I j Wd w b P]
        [C ↦ unary (kept (gridBit (Points.order I j) (Fintype.card (Vertex I)))
          (Layout.points (Points.order I j).length (Fintype.card (Vertex I)))).length ++
            Points.gridded r ρ I j Wd w b C])
      (readerCost (Layout.points (Points.order I j).length (Fintype.card (Vertex I)))) := by
  have ne : ∀ {x y : Layout.Reg}, x ≠ y → ρ x ≠ ρ y := fun h e => h (hρ e)
  refine reader_runs hnd _ _ _ ?_ ?_ hF hT
  · simp only [Points.gridded, Points.gridOn, Function.update_self]
    exact mask_bits _ _
  · simp only [Points.gridded, Points.gridOn, Function.update_apply,
      ne (show Layout.Reg.grid .G ≠ .grid .Mask by decide),
      ne (show Layout.Reg.grid .G ≠ .Bt by decide), ne (show Layout.Reg.grid .G ≠ .Dt by decide),
      ne (show Layout.Reg.grid .G ≠ .Pc by decide), ne (show Layout.Reg.grid .G ≠ .Qc by decide),
      ne (show Layout.Reg.grid .G ≠ .Wd by decide), ite_false, ite_true]
    rfl

end HasseCounting.Stack.Reader
