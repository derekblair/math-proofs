import HasseMinorBuild

/-! All minor tests of one integer table on stacks. A binary odometer runs over
the words of `c+M` digits. In each round the first `c` digits select columns
and the last `M` digits select rows; the rows not selected are free. When as
many columns as rows are selected, the raw test and the augmented tests over
the free rows run and add their failures to `Bad`. -/
namespace HasseCounting.Stack.Minor
open Odometer Arith Routines Records
set_option maxHeartbeats 2500000

/-! ### Selections -/

/-- The positions below `n`, counted from `o`, whose digit in `w` is nonzero. -/
def picks (w : List ℕ) (o n : ℕ) : List ℕ := (List.range n).filter fun i => w.getD (o+i) 0 ≠ 0

/-- The positions below `n`, counted from `o`, whose digit in `w` is zero. -/
def skips (w : List ℕ) (o n : ℕ) : List ℕ := (List.range n).filter fun i => w.getD (o+i) 0 = 0

theorem picks_succ (w : List ℕ) (o n : ℕ) :
    picks w o (n+1) = picks w o n ++ if w.getD (o+n) 0 ≠ 0 then [n] else [] := by
  by_cases h : w[o+n]?.getD 0 = 0 <;> simp [picks,List.range_succ,List.filter_append,h]

theorem skips_succ (w : List ℕ) (o n : ℕ) :
    skips w o (n+1) = skips w o n ++ if w.getD (o+n) 0 ≠ 0 then [] else [n] := by
  by_cases h : w[o+n]?.getD 0 = 0 <;> simp [skips,List.range_succ,List.filter_append,h]

theorem lt_of_mem_picks {w : List ℕ} {o n i : ℕ} (h : i ∈ picks w o n) : i < n :=
  List.mem_range.mp (List.mem_filter.mp h).1

theorem lt_of_mem_skips {w : List ℕ} {o n i : ℕ} (h : i ∈ skips w o n) : i < n :=
  List.mem_range.mp (List.mem_filter.mp h).1

theorem length_picks_le (w : List ℕ) (o n : ℕ) : (picks w o n).length ≤ n :=
  (List.length_filter_le _ _).trans (by simp)

theorem length_skips_le (w : List ℕ) (o n : ℕ) : (skips w o n).length ≤ n :=
  (List.length_filter_le _ _).trans (by simp)

theorem length_ulist_le {l : List ℕ} {L : ℕ} (h : ∀ a ∈ l, a ≤ L) :
    (ulist l).length ≤ l.length*(L+1) := by
  rw [length_ulist]
  have := List.sum_le_length_nsmul l L h
  rw [smul_eq_mul] at this
  rw [Nat.mul_succ]
  omega

/-- The failures of the round on the word `w`: the raw and augmented tests of the
selected columns and rows when there are as many of each, and none otherwise. -/
def roundBad (W : ℕ) (P : ℕ → ℕ → ℤ) (c M : ℕ) (w : List ℕ) : ℕ :=
  if (picks w 0 c).length = (picks w c M).length then
    rawBad W P (picks w c M) (picks w 0 c) +
      ((skips w c M).map (augBad W P (picks w c M) (picks w 0 c))).sum
  else 0

/-- The failures of all rounds of the odometer over `c+M` binary digits. -/
def minorsBad (W : ℕ) (P : ℕ → ℕ → ℤ) (c M : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (2^(c+M)), roundBad W P c M (unrank 2 (c+M) (2^(c+M)-1-j))

/-! ### Flows -/

variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-- Report the top bit of `A` and leave it in place. -/
def topCode (A : K) : Code K Bool := .take A fun
  | some b => .put A b (.jump b)
  | none => .jump false

theorem topCode_eq {A : K} {s : Store K} {b : Bool} {l : List Bool} (h : s A = b :: l) :
    execute (topCode A) s = (some b,s) := by
  have e : s[A ↦ b :: l] = s := by
    rw [← h]
    exact Function.update_eq_self A s
  simp [topCode,execute,h,e]

variable (r : Reg → K)

/-- Read a column digit. A nonzero digit selects the column: its table offset on
`Cb` is pushed on `Cols` and counted on `Nc`. The offset advances by `M` and the
digit moves to `Ds`. -/
def colStep : Flow K :=
  .seq (.test (topCode (r .D))
      (.seq (put (r .Cols) false) (.seq (copyAll (r .Cb) (r .Cols) (r .T)) (put (r .Nc) true)))
      .nop)
    (.seq (copyAll (r .Mz) (r .Cb) (r .T)) (transferRun (r .D) (r .Ds) (r .T)))

/-- Read a row digit. A nonzero digit selects the row on `Q`: it is pushed on `Rows`
and counted on `Nr`; a zero digit frees the row onto `Free`. The row advances and
the digit moves to `Ds`. -/
def rowStep : Flow K :=
  .seq (.test (topCode (r .D))
      (.seq (put (r .Rows) false) (.seq (copyAll (r .Q) (r .Rows) (r .T)) (put (r .Nr) true)))
      (.seq (put (r .Free) false) (copyAll (r .Q) (r .Free) (r .T))))
    (.seq (put (r .Q) true) (transferRun (r .D) (r .Ds) (r .T)))

/-- Split the word on `D` into selected columns, selected rows and free rows; the
word is restored on `D`. -/
def split : Flow K :=
  .seq (times (r .Cn) (r .Cn') (colStep r)) (.seq (dropAll (r .Cb))
    (.seq (times (r .Mz) (r .Mz') (rowStep r)) (.seq (dropAll (r .Q))
      (transferAll (r .Ds) (r .D) (r .T)))))

/-- One round: split the word and, when as many columns as rows are selected, run
the raw test and the augmented tests; then clear the selections. -/
def round : Flow K :=
  .seq (split r) (.seq (cmpFlow (r .Nc) (r .Nr) (r .X) (r .Y) (r .R) (· == .eq))
    (.seq (guard (r .R) (.seq (rawTest r) (augTests r)))
      (.seq (dropAll (r .Cols)) (.seq (dropAll (r .Rows)) (.seq (dropAll (r .Free))
        (.seq (dropAll (r .Nc)) (dropAll (r .Nr))))))))

/-- All minor tests of the table on `Ptab`: a binary odometer over `c+M` digits runs
the rounds, and their failures add up on `Bad`. -/
def minors : Flow K :=
  .seq (put (r .B) true) (.seq (copyAll (r .Cn) (r .L) (r .T))
    (.seq (copyAll (r .Mz) (r .L) (r .T))
      (.seq (Odometer.start (r .D) (r .E) (r .B) (r .T) (r .L))
        (.seq (sweep (r .D) (r .E) (r .B) (r .T) (r .F) (round r))
          (.seq (dropAll (r .D)) (.seq (dropAll (r .B)) (dropAll (r .L))))))))

/-! ### Costs -/

/-- A bound on the split of a word of `c+M` binary digits. -/
def splitCost (c M : ℕ) : ℕ :=
  c*(2*(c*M)+2*M+12+1)+c+2 + (c*M+1) + (M*(2*M+11+1)+M+2) + (M+1) + (6*(c+M)+1)

/-- A bound on the tests of one round, over every possible number of selected columns. -/
def testsCost (M c W : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (c+1), (rawCost n M c W + augsCost M n M c W)

/-- A bound on one round. -/
def roundCost (M c W : ℕ) : ℕ :=
  splitCost c M + (3*c+3) + (1 + testsCost M c W) +
    ((c*(c*M+1)+1) + (M*(M+1)+1) + (M*(M+1)+1) + (c+1) + (M+1))

/-- A bound on all minor tests of an `M` by `c` table. -/
def minorsCost (M c W : ℕ) : ℕ :=
  1 + (2*c+2) + (2*M+2) + (2*(c+M)+2+((c+M)*(2*(2-1)+4)+1)) +
    (2^(c+M)*(roundCost M c W+(c+M)*(2*2+6)+5)+1) + ((c+M)*(1+1)+1) + 2 + (c+M+1)

/-! ### Runs -/

/-- The stores of the column loop after `j` digits. -/
def colSplit (s : Store K) (w : List ℕ) (M j : ℕ) : Store K :=
  s[r .D ↦ ulist (w.drop j)][r .Ds ↦ ulist (w.take j).reverse][r .Cb ↦ unary (j*M)]
    [r .Cols ↦ ulist ((picks w 0 j).map (· * M)).reverse][r .Nc ↦ unary (picks w 0 j).length]

/-- The stores of the row loop after `j` row digits. -/
def rowSplit (s : Store K) (w : List ℕ) (c M j : ℕ) : Store K :=
  s[r .D ↦ ulist (w.drop (c+j))][r .Ds ↦ ulist (w.take (c+j)).reverse]
    [r .Cols ↦ ulist ((picks w 0 c).map (· * M)).reverse][r .Nc ↦ unary (picks w 0 c).length]
    [r .Q ↦ unary j][r .Rows ↦ ulist (picks w c j).reverse][r .Nr ↦ unary (picks w c j).length]
    [r .Free ↦ ulist (skips w c j).reverse]

variable {r}

theorem colStep_avoids (hr : Function.Injective r) {x : Reg}
    (hx : x ∉ [Reg.D,.Cols,.Cb,.T,.Nc,.Mz,.Ds]) : (colStep r).Avoids (r x) := by
  have ne : ∀ {a : Reg}, a ∈ [Reg.D,.Cols,.Cb,.T,.Nc,.Mz,.Ds] → r a ≠ r x :=
    fun ha e => hx (hr e ▸ ha)
  have h1 := ne (a := .D) (by simp)
  have h2 := ne (a := .Cols) (by simp)
  have h3 := ne (a := .Cb) (by simp)
  have h4 := ne (a := .T) (by simp)
  have h5 := ne (a := .Nc) (by simp)
  have h6 := ne (a := .Mz) (by simp)
  have h7 := ne (a := .Ds) (by simp)
  simp [colStep,topCode,put,copyAll,forkAll,forkCode,moveAll,allCode,transferRun,moveRun,
    runCode,Flow.Avoids,Code.avoids,h1,h2,h3,h4,h5,h6,h7]

theorem rowStep_avoids (hr : Function.Injective r) {x : Reg}
    (hx : x ∉ [Reg.D,.Rows,.Q,.T,.Nr,.Free,.Ds]) : (rowStep r).Avoids (r x) := by
  have ne : ∀ {a : Reg}, a ∈ [Reg.D,.Rows,.Q,.T,.Nr,.Free,.Ds] → r a ≠ r x :=
    fun ha e => hx (hr e ▸ ha)
  have h1 := ne (a := .D) (by simp)
  have h2 := ne (a := .Rows) (by simp)
  have h3 := ne (a := .Q) (by simp)
  have h4 := ne (a := .T) (by simp)
  have h5 := ne (a := .Nr) (by simp)
  have h6 := ne (a := .Free) (by simp)
  have h7 := ne (a := .Ds) (by simp)
  simp [rowStep,topCode,put,copyAll,forkAll,forkCode,moveAll,allCode,transferRun,moveRun,
    runCode,Flow.Avoids,Code.avoids,h1,h2,h3,h4,h5,h6,h7]

/-- A zero column skips the unary copy. Both sorts of row copy the
current row index, with one extra push for a selected row. -/
def colTicks (M p d : ℕ) := (if d = 0 then 1 else 2*(p*M)+5) + (2*M+2 + (2*d+3))
def rowTicks (q d : ℕ) := (if d = 0 then 2*q+4 else 2*q+5) + (1 + (2*d+3))

def splitTicks (c M : ℕ) (w : List ℕ) :=
  ((∑ j ∈ Finset.range c, (colTicks M j (w.getD j 0) + 1)) + 1 + (c+1)) +
    ((c*M+1) + (((∑ j ∈ Finset.range M, (rowTicks j (w.getD (c+j) 0) + 1)) + 1 + (M+1)) +
      ((M+1) + ((w.reverse.map fun d => 2*d+4).sum + 1))))

theorem splitTicks_le {w : List ℕ} {c M : ℕ} (hw : w.length = c+M)
    (hd : ∀ d ∈ w, d < 2) : splitTicks c M w ≤ splitCost c M := by
  have cols : (∑ j ∈ Finset.range c, (colTicks M j (w.getD j 0)+1)) ≤
      ∑ _j ∈ Finset.range c, (2*(c*M)+2*M+12+1) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have lt := Finset.mem_range.mp hj
    have h : j < w.length := by omega
    rw [List.getD_eq_getElem _ _ h]
    have := hd _ (List.getElem_mem h)
    have le := Nat.mul_le_mul_right M lt.le
    unfold colTicks
    split <;> omega
  have rows : (∑ j ∈ Finset.range M, (rowTicks j (w.getD (c+j) 0)+1)) ≤
      ∑ _j ∈ Finset.range M, (2*M+11+1) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have lt := Finset.mem_range.mp hj
    have h : c+j < w.length := by omega
    rw [List.getD_eq_getElem _ _ h]
    have := hd _ (List.getElem_mem h)
    unfold rowTicks
    split <;> omega
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at cols rows
  have l5 := transfer_cost (l := w.reverse) (L := 1) fun a ha => by
    have := hd a (List.mem_reverse.mp ha)
    omega
  simp only [List.length_reverse,hw] at l5
  unfold splitTicks splitCost
  omega

theorem colStep_exact (hr : Function.Injective r) {s : Store K} {M p d : ℕ} {rest : List ℕ}
    (_hd : d < 2) (hD : s (r .D) = ulist (d :: rest)) (hT : s (r .T) = [])
    (hCb : s (r .Cb) = unary (p*M)) (hMz : s (r .Mz) = unary M) :
    Runs (colStep r) s
      (s[r .D ↦ ulist rest][r .Ds ↦ unary d ++ false :: s (r .Ds)][r .Cb ↦ unary ((p+1)*M)]
        [r .Cols ↦ ulist (if d ≠ 0 then [p*M] else []) ++ s (r .Cols)]
        [r .Nc ↦ unary (if d ≠ 0 then 1 else 0) ++ s (r .Nc)])
      (colTicks M p d) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  let S : Store K := s[r .Cols ↦ ulist (if d ≠ 0 then [p*M] else []) ++ s (r .Cols)]
    [r .Nc ↦ unary (if d ≠ 0 then 1 else 0) ++ s (r .Nc)]
  have c1 : Runs (.test (topCode (r .D)) (.seq (put (r .Cols) false)
      (.seq (copyAll (r .Cb) (r .Cols) (r .T)) (put (r .Nc) true))) .nop) s S (if d = 0 then 1 else 2*(p*M)+5) := by
    rcases d with _ | d
    · have e := topCode_eq (A := r .D) (s := s) (b := false) (l := ulist rest) (by simp [hD])
      refine (Runs.no e Runs.nop).congr ?_ (by split <;> omega)
      simp [S]
    · have e := topCode_eq (A := r .D) (s := s) (b := true)
        (l := unary d ++ false :: ulist rest) (by simp [hD,unary_succ])
      have b2 := copyAll_runs (X := r .Cb) (Y := r .Cols) (T := r .T) (ne (by decide))
        (ne (by decide)) (ne (by decide)) (s := s[r .Cols ↦ false :: s (r .Cols)])
        (by simp [hr',hT])
      have l1 : ((s[r .Cols ↦ false :: s (r .Cols)]) (r .Cb)).length = p*M := by
        simp [hr',hCb]
      have u1 : ∀ l : List Bool, unary 1 ++ l = true :: l := fun _ => rfl
      refine (Runs.yes e ((put_runs _ false s).seq (b2.seq (put_runs _ true _)))).congr ?_ (by split <;> omega)
      funext k
      simp only [S]
      chain_at k [r .Cols,r .Nc]
  have c2 := copyAll_runs (X := r .Mz) (Y := r .Cb) (T := r .T) (ne (by decide))
    (ne (by decide)) (ne (by decide)) (s := S) (by simp [S,hr',hT])
  have c3 := transferRun_runs (A := r .D) (B := r .Ds) (T := r .T) (ne (by decide))
    (ne (by decide)) (ne (by decide)) (a := d) (r := ulist rest)
    (s := S[r .Cb ↦ (S (r .Mz)).reverse ++ S (r .Cb)]) (by simp [S,hr',hD])
    (by simp [S,hr',hT])
  have l2 : (S (r .Mz)).length = M := by simp [S,hr',hMz]
  have hcb : unary M ++ unary (p*M) = unary ((p+1)*M) := by
    rw [← unary_add]
    congr 1
    ring
  refine (c1.seq (c2.seq c3)).congr ?_ (by unfold colTicks; omega)
  funext k
  simp only [S]
  chain_at k [r .D,r .Ds,r .Cb,r .Cols,r .Nc]

theorem colStep_runs (hr : Function.Injective r) {s : Store K} {M p d : ℕ} {rest : List ℕ}
    (hd : d < 2) (hD : s (r .D) = ulist (d :: rest)) (hT : s (r .T) = [])
    (hCb : s (r .Cb) = unary (p*M)) (hMz : s (r .Mz) = unary M) :
    RunsLE (colStep r) s
      (s[r .D ↦ ulist rest][r .Ds ↦ unary d ++ false :: s (r .Ds)][r .Cb ↦ unary ((p+1)*M)]
        [r .Cols ↦ ulist (if d ≠ 0 then [p*M] else []) ++ s (r .Cols)]
        [r .Nc ↦ unary (if d ≠ 0 then 1 else 0) ++ s (r .Nc)])
      (2*(p*M)+2*M+12) :=
  (colStep_exact hr hd hD hT hCb hMz).le (by unfold colTicks; split <;> omega)

theorem rowStep_exact (hr : Function.Injective r) {s : Store K} {q d : ℕ} {rest : List ℕ}
    (_hd : d < 2) (hD : s (r .D) = ulist (d :: rest)) (hT : s (r .T) = [])
    (hQ : s (r .Q) = unary q) :
    Runs (rowStep r) s
      (s[r .D ↦ ulist rest][r .Ds ↦ unary d ++ false :: s (r .Ds)][r .Q ↦ unary (q+1)]
        [r .Rows ↦ ulist (if d ≠ 0 then [q] else []) ++ s (r .Rows)]
        [r .Nr ↦ unary (if d ≠ 0 then 1 else 0) ++ s (r .Nr)]
        [r .Free ↦ ulist (if d ≠ 0 then [] else [q]) ++ s (r .Free)])
      (rowTicks q d) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  let S : Store K := s[r .Rows ↦ ulist (if d ≠ 0 then [q] else []) ++ s (r .Rows)]
    [r .Nr ↦ unary (if d ≠ 0 then 1 else 0) ++ s (r .Nr)]
    [r .Free ↦ ulist (if d ≠ 0 then [] else [q]) ++ s (r .Free)]
  have c1 : Runs (.test (topCode (r .D)) (.seq (put (r .Rows) false)
      (.seq (copyAll (r .Q) (r .Rows) (r .T)) (put (r .Nr) true)))
      (.seq (put (r .Free) false) (copyAll (r .Q) (r .Free) (r .T)))) s S (if d = 0 then 2*q+4 else 2*q+5) := by
    rcases d with _ | d
    · have e := topCode_eq (A := r .D) (s := s) (b := false) (l := ulist rest) (by simp [hD])
      have b2 := copyAll_runs (X := r .Q) (Y := r .Free) (T := r .T) (ne (by decide))
        (ne (by decide)) (ne (by decide)) (s := s[r .Free ↦ false :: s (r .Free)])
        (by simp [hr',hT])
      have l1 : ((s[r .Free ↦ false :: s (r .Free)]) (r .Q)).length = q := by simp [hr',hQ]
      refine (Runs.no e ((put_runs _ false s).seq b2)).congr ?_ (by split <;> omega)
      funext k
      simp only [S]
      chain_at k [r .Rows,r .Nr,r .Free]
    · have e := topCode_eq (A := r .D) (s := s) (b := true)
        (l := unary d ++ false :: ulist rest) (by simp [hD,unary_succ])
      have b2 := copyAll_runs (X := r .Q) (Y := r .Rows) (T := r .T) (ne (by decide))
        (ne (by decide)) (ne (by decide)) (s := s[r .Rows ↦ false :: s (r .Rows)])
        (by simp [hr',hT])
      have l1 : ((s[r .Rows ↦ false :: s (r .Rows)]) (r .Q)).length = q := by simp [hr',hQ]
      have u1 : ∀ l : List Bool, unary 1 ++ l = true :: l := fun _ => rfl
      refine (Runs.yes e ((put_runs _ false s).seq (b2.seq (put_runs _ true _)))).congr ?_ (by split <;> omega)
      funext k
      simp only [S]
      chain_at k [r .Rows,r .Nr,r .Free]
  have c2 := put_runs (r .Q) true S
  have c3 := transferRun_runs (A := r .D) (B := r .Ds) (T := r .T) (ne (by decide))
    (ne (by decide)) (ne (by decide)) (a := d) (r := ulist rest)
    (s := S[r .Q ↦ true :: S (r .Q)]) (by simp [S,hr',hD]) (by simp [S,hr',hT])
  have hq : true :: unary q = unary (q+1) := (unary_succ q).symm
  refine (c1.seq (c2.seq c3)).congr ?_ (by unfold rowTicks; omega)
  funext k
  simp only [S]
  chain_at k [r .D,r .Ds,r .Q,r .Rows,r .Nr,r .Free]

theorem rowStep_runs (hr : Function.Injective r) {s : Store K} {q d : ℕ} {rest : List ℕ}
    (hd : d < 2) (hD : s (r .D) = ulist (d :: rest)) (hT : s (r .T) = [])
    (hQ : s (r .Q) = unary q) :
    RunsLE (rowStep r) s
      (s[r .D ↦ ulist rest][r .Ds ↦ unary d ++ false :: s (r .Ds)][r .Q ↦ unary (q+1)]
        [r .Rows ↦ ulist (if d ≠ 0 then [q] else []) ++ s (r .Rows)]
        [r .Nr ↦ unary (if d ≠ 0 then 1 else 0) ++ s (r .Nr)]
        [r .Free ↦ ulist (if d ≠ 0 then [] else [q]) ++ s (r .Free)])
      (2*q+11) :=
  (rowStep_exact hr hd hD hT hQ).le (by unfold rowTicks; split <;> omega)

theorem split_exact (hr : Function.Injective r) {s : Store K} {c M : ℕ} {w : List ℕ}
    (hw : w.length = c+M) (hd : ∀ d ∈ w, d < 2) (hD : s (r .D) = ulist w)
    (hT : s (r .T) = []) (hCn : s (r .Cn) = unary c) (hCn' : s (r .Cn') = [])
    (hMz : s (r .Mz) = unary M) (hMz' : s (r .Mz') = [])
    (h0 : ∀ x ∈ [Reg.Ds,.Cb,.Q,.Cols,.Rows,.Free,.Nc,.Nr], s (r x) = []) :
    Runs (split r) s
      (s[r .Cols ↦ ulist ((picks w 0 c).map (· * M)).reverse][r .Nc ↦ unary (picks w 0 c).length]
        [r .Rows ↦ ulist (picks w c M).reverse][r .Nr ↦ unary (picks w c M).length]
        [r .Free ↦ ulist (skips w c M).reverse])
      (splitTicks c M w) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  have zDs := h0 .Ds (by simp)
  have zCb := h0 .Cb (by simp)
  have zQ := h0 .Q (by simp)
  have zCols := h0 .Cols (by simp)
  have zRows := h0 .Rows (by simp)
  have zFree := h0 .Free (by simp)
  have zNc := h0 .Nc (by simp)
  have zNr := h0 .Nr (by simp)
  -- the column loop
  have cbody : ∀ j < c, Runs (colStep r) (colSplit r s w M j) (colSplit r s w M (j+1))
      (colTicks M j (w.getD j 0)) := by
    intro j hj
    have hjw : j < w.length := by omega
    have hg : w.getD (0+j) 0 = w[j] := by rw [Nat.zero_add,List.getD_eq_getElem _ _ hjw]
    have f := colStep_exact hr (s := colSplit r s w M j) (M := M) (p := j) (d := w[j])
      (rest := w.drop (j+1)) (hd _ (List.getElem_mem hjw))
      (by rw [← List.drop_eq_getElem_cons hjw]; simp [colSplit,hr'])
      (by simp [colSplit,hr',hT]) (by simp [colSplit,hr']) (by simp [colSplit,hr',hMz])
    have e1 := take_succ_reverse hjw
    have eC : ulist ((picks w 0 (j+1)).map (· * M)).reverse =
        ulist (if w[j] ≠ 0 then [j*M] else []) ++ ulist ((picks w 0 j).map (· * M)).reverse := by
      rw [picks_succ,hg,List.map_append,List.reverse_append,ulist_append]
      by_cases h : w[j] = 0 <;> simp [h]
    have eN : unary (picks w 0 (j+1)).length =
        unary (if w[j] ≠ 0 then 1 else 0) ++ unary (picks w 0 j).length := by
      rw [← unary_add,picks_succ,hg,List.length_append]
      congr 1
      have : (if w[j] ≠ 0 then [j] else []).length = if w[j] ≠ 0 then 1 else 0 := by
        split_ifs <;> rfl
      rw [this]
      omega
    refine f.congr ?_ ?_
    · funext k
      simp only [colSplit,e1,eC,eN]
      chain_at k [r .D,r .Ds,r .Cb,r .Cols,r .Nc]
    · rw [List.getD_eq_getElem _ _ hjw]
  have t1 := times_runs (I := r .Cn) (I' := r .Cn') (ne (by decide))
    (colStep_avoids hr (by decide)) (colStep_avoids hr (by decide)) c (colSplit r s w M)
    (fun j => colTicks M j (w.getD j 0)) cbody
  have e0 : (colSplit r s w M 0)[r .Cn ↦ unary c][r .Cn' ↦ []] = s := by
    funext k
    simp only [colSplit,List.drop_zero,List.take_zero,List.reverse_nil,ulist_nil,Nat.zero_mul,
      unary_zero]
    have p0 : picks w 0 0 = [] := rfl
    chain_at k [r .D,r .Ds,r .Cb,r .Cols,r .Nc,r .Cn,r .Cn']
  have ec : (colSplit r s w M c)[r .Cn ↦ unary c][r .Cn' ↦ []] = colSplit r s w M c := by
    funext k
    simp only [colSplit]
    chain_at k [r .D,r .Ds,r .Cb,r .Cols,r .Nc,r .Cn,r .Cn']
  rw [e0,ec] at t1
  have t2 := dropAll_eq (A := r .Cb) (unary (c*M)) (s := colSplit r s w M c)
    (by simp [colSplit,hr'])
  -- the row loop
  have rbody : ∀ j < M, Runs (rowStep r) (rowSplit r s w c M j) (rowSplit r s w c M (j+1))
      (rowTicks j (w.getD (c+j) 0)) := by
    intro j hj
    have hjw : c+j < w.length := by omega
    have hg : w.getD (c+j) 0 = w[c+j] := List.getD_eq_getElem _ _ hjw
    have f := rowStep_exact hr (s := rowSplit r s w c M j) (q := j) (d := w[c+j])
      (rest := w.drop (c+(j+1))) (hd _ (List.getElem_mem hjw))
      (by rw [show c+(j+1) = c+j+1 by omega,← List.drop_eq_getElem_cons hjw]; simp [rowSplit,hr'])
      (by simp [rowSplit,hr',hT]) (by simp [rowSplit,hr'])
    have e1 : ulist (w.take (c+(j+1))).reverse =
        unary w[c+j] ++ false :: ulist (w.take (c+j)).reverse := take_succ_reverse hjw
    have eR : ulist (picks w c (j+1)).reverse =
        ulist (if w[c+j] ≠ 0 then [j] else []) ++ ulist (picks w c j).reverse := by
      rw [picks_succ,hg,List.reverse_append,ulist_append]
      by_cases h : w[c+j] = 0 <;> simp [h]
    have eN : unary (picks w c (j+1)).length =
        unary (if w[c+j] ≠ 0 then 1 else 0) ++ unary (picks w c j).length := by
      rw [← unary_add,picks_succ,hg,List.length_append]
      congr 1
      have : (if w[c+j] ≠ 0 then [j] else []).length = if w[c+j] ≠ 0 then 1 else 0 := by
        split_ifs <;> rfl
      rw [this]
      omega
    have eF : ulist (skips w c (j+1)).reverse =
        ulist (if w[c+j] ≠ 0 then [] else [j]) ++ ulist (skips w c j).reverse := by
      rw [skips_succ,hg,List.reverse_append,ulist_append]
      by_cases h : w[c+j] = 0 <;> simp [h]
    refine f.congr ?_ (by rw [hg])
    funext k
    simp only [rowSplit,e1,eR,eN,eF]
    chain_at k [r .D,r .Ds,r .Cols,r .Nc,r .Q,r .Rows,r .Nr,r .Free]
  have t3 := times_runs (I := r .Mz) (I' := r .Mz') (ne (by decide))
    (rowStep_avoids hr (by decide)) (rowStep_avoids hr (by decide)) M (rowSplit r s w c M)
    (fun j => rowTicks j (w.getD (c+j) 0)) rbody
  have f0 : (rowSplit r s w c M 0)[r .Mz ↦ unary M][r .Mz' ↦ []] =
      (colSplit r s w M c)[r .Cb ↦ []] := by
    funext k
    simp only [rowSplit,colSplit,Nat.add_zero,unary_zero]
    have p0 : picks w c 0 = [] := rfl
    have q0 : skips w c 0 = [] := rfl
    chain_at k [r .D,r .Ds,r .Cb,r .Cols,r .Nc,r .Q,r .Rows,r .Nr,r .Free,r .Mz,r .Mz']
  have fM : (rowSplit r s w c M M)[r .Mz ↦ unary M][r .Mz' ↦ []] = rowSplit r s w c M M := by
    funext k
    simp only [rowSplit]
    chain_at k [r .D,r .Ds,r .Cols,r .Nc,r .Q,r .Rows,r .Nr,r .Free,r .Mz,r .Mz']
  rw [f0,fM] at t3
  have t4 := dropAll_eq (A := r .Q) (unary M) (s := rowSplit r s w c M M)
    (by simp [rowSplit,hr'])
  have hwt : w.take (c+M) = w := List.take_of_length_le (by omega)
  have hwd : w.drop (c+M) = [] := List.drop_eq_nil_of_le (by omega)
  have t5 := transferAll_runs (A := r .Ds) (B := r .D) (T := r .T) (ne (by decide))
    (ne (by decide)) (ne (by decide)) w.reverse (s := (rowSplit r s w c M M)[r .Q ↦ []])
    (by simp [rowSplit,hr',hwt]) (by simp [rowSplit,hr',hT])
  refine (t1.seq (t2.seq (t3.seq (t4.seq t5)))).congr ?_ ?_
  · funext k
    simp only [rowSplit,hwd,hwt,List.reverse_reverse,ulist_nil]
    chain_at k [r .D,r .Ds,r .Cols,r .Nc,r .Q,r .Rows,r .Nr,r .Free]
  · simp only [length_unary,splitTicks]

theorem split_runs (hr : Function.Injective r) {s : Store K} {c M : ℕ} {w : List ℕ}
    (hw : w.length = c+M) (hd : ∀ d ∈ w, d < 2) (hD : s (r .D) = ulist w)
    (hT : s (r .T) = []) (hCn : s (r .Cn) = unary c) (hCn' : s (r .Cn') = [])
    (hMz : s (r .Mz) = unary M) (hMz' : s (r .Mz') = [])
    (h0 : ∀ x ∈ [Reg.Ds,.Cb,.Q,.Cols,.Rows,.Free,.Nc,.Nr], s (r x) = []) :
    RunsLE (split r) s
      (s[r .Cols ↦ ulist ((picks w 0 c).map (· * M)).reverse][r .Nc ↦ unary (picks w 0 c).length]
        [r .Rows ↦ ulist (picks w c M).reverse][r .Nr ↦ unary (picks w c M).length]
        [r .Free ↦ ulist (skips w c M).reverse])
      (splitCost c M) :=
  (split_exact hr hw hd hD hT hCn hCn' hMz hMz' h0).le (splitTicks_le hw hd)

/-- Only square selections run the minor tests. The free rows are
visited in the order in which the split left them on the stack. -/
def testsTicks (M c W : ℕ) (P : ℕ → ℕ → ℤ) (w : List ℕ) :=
  let ps := picks w 0 c
  let qs := picks w c M
  if ps.length = qs.length then
    rawTicks M W P qs ps + augsTicks M W P qs ps (skips w c M).reverse
  else 0

def roundCharge (M c : ℕ) (w : List ℕ) (tests : ℕ) :=
  let ps := picks w 0 c
  let qs := picks w c M
  splitTicks c M w + (3*min ps.length qs.length+3) + (tests+1) +
    (((ulist (ps.map (· * M)).reverse).length+1) + ((ulist qs.reverse).length+1) +
      ((ulist (skips w c M).reverse).length+1) + (ps.length+1) + (qs.length+1))

def roundTicks (M c W : ℕ) (P : ℕ → ℕ → ℤ) (w : List ℕ) :=
  roundCharge M c w (testsTicks M c W P w)

theorem testsTicks_le (M c W : ℕ) (P : ℕ → ℕ → ℤ) (w : List ℕ) :
    testsTicks M c W P w ≤ testsCost M c W := by
  simp only [testsTicks]
  split
  · rename_i hxy
    have hb : rawCost (picks w 0 c).length M c W + augsCost M (picks w 0 c).length M c W ≤
        testsCost M c W := by
      unfold testsCost
      exact Finset.single_le_sum (f := fun n => rawCost n M c W + augsCost M n M c W)
        (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (length_picks_le w 0 c)))
    have hf : augsCost (skips w c M).reverse.length (picks w 0 c).length M c W ≤
        augsCost M (picks w 0 c).length M c W := by
      have := length_skips_le w c M
      unfold augsCost
      rw [List.length_reverse]
      have h1 := Nat.mul_le_mul_right (augCost (picks w 0 c).length M c W + 1) this
      have h2 := Nat.mul_le_mul_right (2*M+4) this
      omega
    have hp : ∀ p ∈ picks w 0 c, p < c := fun _ h => lt_of_mem_picks h
    have hq : ∀ q ∈ picks w c M, q < M := fun _ h => lt_of_mem_picks h
    have hk : ∀ k ∈ (skips w c M).reverse, k < M :=
      fun _ h => lt_of_mem_skips (List.mem_reverse.mp h)
    exact (Nat.add_le_add (rawTicks_le W (P := P) hxy.symm hp hq)
      ((augsTicks_le W (P := P) hxy.symm hp hq hk).trans hf)).trans hb
  · exact Nat.zero_le _

theorem roundTicks_le {M c : ℕ} (W : ℕ) (P : ℕ → ℕ → ℤ) {w : List ℕ}
    (hw : w.length = c+M) (hd : ∀ d ∈ w, d < 2) :
    roundTicks M c W P w ≤ roundCost M c W := by
  have splitBound := splitTicks_le hw hd
  have testsBound := testsTicks_le M c W P w
  have lC : (ulist ((picks w 0 c).map (· * M)).reverse).length ≤ c*(c*M+1) := by
    refine (length_ulist_le (L := c*M) ?_).trans ?_
    · intro a ha
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
      exact Nat.mul_le_mul_right M (lt_of_mem_picks hp').le
    · simp only [List.length_reverse,List.length_map]
      exact Nat.mul_le_mul_right _ (length_picks_le w 0 c)
  have lR : (ulist (picks w c M).reverse).length ≤ M*(M+1) := by
    refine (length_ulist_le (L := M) ?_).trans ?_
    · intro a ha
      exact (lt_of_mem_picks (List.mem_reverse.mp ha)).le
    · simp only [List.length_reverse]
      exact Nat.mul_le_mul_right _ (length_picks_le w c M)
  have lF : (ulist (skips w c M).reverse).length ≤ M*(M+1) := by
    refine (length_ulist_le (L := M) ?_).trans ?_
    · intro a ha
      exact (lt_of_mem_skips (List.mem_reverse.mp ha)).le
    · simp only [List.length_reverse]
      exact Nat.mul_le_mul_right _ (length_skips_le w c M)
  have l1 := length_picks_le w 0 c
  have l2 := length_picks_le w c M
  have lm := Nat.min_le_left (picks w 0 c).length (picks w c M).length
  simp only [roundTicks,roundCharge,roundCost]
  omega

theorem round_exact (hr : Function.Injective r) {M c W : ℕ} {P : ℕ → ℕ → ℤ} {s : Store K}
    (hs : Frame r M c W (pTable M c W P) s) {w : List ℕ} (hw : w.length = c+M)
    (hd : ∀ d ∈ w, d < 2) (hD : s (r .D) = ulist w)
    (h0 : ∀ x ∈ [Reg.Ds,.Cb,.Q,.Cols,.Rows,.Free,.Nc,.Nr,.Cols',.Rows',.Free',.det .tab,
      .det .size], s (r x) = []) :
    Runs (round r) s (s[r .Bad ↦ unary (roundBad W P c M w) ++ s (r .Bad)])
      (roundTicks M c W P w) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  have z := hs.empty
  have zCols := h0 .Cols (by simp)
  have zRows := h0 .Rows (by simp)
  have zFree := h0 .Free (by simp)
  have zNc := h0 .Nc (by simp)
  have zNr := h0 .Nr (by simp)
  have zC' := h0 .Cols' (by simp)
  have zR' := h0 .Rows' (by simp)
  have zF' := h0 .Free' (by simp)
  have zt := h0 (.det .tab) (by simp)
  have zz := h0 (.det .size) (by simp)
  have c1 := split_exact hr hw hd hD (z .T (by decide)) hs.cn (z .Cn' (by decide)) hs.mz
    (z .Mz' (by decide)) (fun x hx => h0 x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
      rcases hx with h|h|h|h|h|h|h|h <;> simp [h]))
  let s1 : Store K := s[r .Cols ↦ ulist ((picks w 0 c).map (· * M)).reverse]
    [r .Nc ↦ unary (picks w 0 c).length][r .Rows ↦ ulist (picks w c M).reverse]
    [r .Nr ↦ unary (picks w c M).length][r .Free ↦ ulist (skips w c M).reverse]
  have hs1 : Frame r M c W (pTable M c W P) s1 :=
    ((((hs.update hr (by decide) _).update hr (by decide) _).update hr (by decide) _).update hr
      (by decide) _).update hr (by decide) _
  have c2 := cmpFlow_runs (X := r .Nc) (Y := r .Nr) (X' := r .X) (Y' := r .Y) (R := r .R)
    ⟨ne (by decide),ne (by decide),ne (by decide),ne (by decide),ne (by decide),ne (by decide),
      ne (by decide),ne (by decide),ne (by decide),ne (by decide)⟩ (· == .eq)
    (x := (picks w 0 c).length) (y := (picks w c M).length) (s := s1) (by simp [s1,hr'])
    (by simp [s1,hr']) (by simp [s1,hr',z .X (by decide)]) (by simp [s1,hr',z .Y (by decide)])
  have hp : ∀ p ∈ picks w 0 c, p < c := fun _ h => lt_of_mem_picks h
  have hq : ∀ q ∈ picks w c M, q < M := fun _ h => lt_of_mem_picks h
  have g : Runs (guard (r .R) (.seq (rawTest r) (augTests r)))
      (s1[r .R ↦ (compare (picks w 0 c).length (picks w c M).length == .eq) :: s1 (r .R)])
      (s1[r .Bad ↦ unary (roundBad W P c M w) ++ s (r .Bad)]) (testsTicks M c W P w+1) := by
    by_cases hxy : (picks w 0 c).length = (picks w c M).length
    · have e : execute (popCode (r .R)) (s1[r .R ↦ (compare (picks w 0 c).length
          (picks w c M).length == .eq) :: s1 (r .R)]) = (some true,s1) := by
        simp [popCode,execute,hxy]
      have g1 := rawTest_exact hr hs1 (ps := picks w 0 c) (qs := picks w c M) hxy.symm hp hq
        (by simp [s1,hr']) (by simp [s1,hr']) (by simp [s1,hr']) (by simp [s1,hr',zC'])
        (by simp [s1,hr',zR']) (by simp [s1,hr',zt]) (by simp [s1,hr',zz])
      have g2 := augTests_exact hr (hs1.update hr (x := .Bad) (by decide)
          (unary (rawBad W P (picks w c M) (picks w 0 c)) ++ s1 (r .Bad)))
        (ps := picks w 0 c) (qs := picks w c M) (fs := (skips w c M).reverse) hxy.symm hp hq
        (fun _ h => lt_of_mem_skips (List.mem_reverse.mp h))
        (by simp [s1,hr']) (by simp [s1,hr']) (by simp [s1,hr']) (by simp [s1,hr'])
        (by simp [s1,hr',zF']) (by simp [s1,hr',zC']) (by simp [s1,hr',zR'])
        (by simp [s1,hr',zt]) (by simp [s1,hr',zz])
      refine (Runs.yes e (g1.seq g2)).congr ?_ (by simp only [testsTicks,hxy,↓reduceIte])
      have es : unary (((skips w c M).map (augBad W P (picks w c M) (picks w 0 c))).sum) ++
          (unary (rawBad W P (picks w c M) (picks w 0 c)) ++ s (r .Bad)) =
          unary (roundBad W P c M w) ++ s (r .Bad) := by
        rw [unary_append_unary,roundBad,ite_eq_left_of_eq_true _ _ (eq_true hxy)]
      funext k
      simp only [s1]
      chain_at k [r .Cols,r .Nc,r .Rows,r .Nr,r .Free,r .Bad]
    · have e : execute (popCode (r .R)) (s1[r .R ↦ (compare (picks w 0 c).length
          (picks w c M).length == .eq) :: s1 (r .R)]) = (some false,s1) := by
        simp [popCode,execute,compare_eq_eq,hxy]
      refine (Runs.no e Runs.nop).congr ?_ (by simp only [testsTicks,hxy,↓reduceIte])
      have es : roundBad W P c M w = 0 := by simp only [roundBad,hxy,↓reduceIte]
      funext k
      simp only [s1,es,unary_zero,List.nil_append]
      chain_at k [r .Cols,r .Nc,r .Rows,r .Nr,r .Free,r .Bad]
  let s2 : Store K := s1[r .Bad ↦ unary (roundBad W P c M w) ++ s (r .Bad)]
  have d1 := dropAll_eq (A := r .Cols) (ulist ((picks w 0 c).map (· * M)).reverse) (s := s2)
    (by simp [s2,s1,hr'])
  have d2 := dropAll_eq (A := r .Rows) (ulist (picks w c M).reverse) (s := s2[r .Cols ↦ []])
    (by simp [s2,s1,hr'])
  have d3 := dropAll_eq (A := r .Free) (ulist (skips w c M).reverse)
    (s := s2[r .Cols ↦ []][r .Rows ↦ []]) (by simp [s2,s1,hr'])
  have d4 := dropAll_eq (A := r .Nc) (unary (picks w 0 c).length)
    (s := s2[r .Cols ↦ []][r .Rows ↦ []][r .Free ↦ []]) (by simp [s2,s1,hr'])
  have d5 := dropAll_eq (A := r .Nr) (unary (picks w c M).length)
    (s := s2[r .Cols ↦ []][r .Rows ↦ []][r .Free ↦ []][r .Nc ↦ []]) (by simp [s2,s1,hr'])
  refine (c1.seq (c2.seq (g.seq (d1.seq (d2.seq (d3.seq (d4.seq d5))))))).congr ?_ ?_
  · funext k
    simp only [s2,s1]
    chain_at k [r .Cols,r .Nc,r .Rows,r .Nr,r .Free,r .Bad]
  · simp only [length_unary,roundTicks,roundCharge,Nat.add_assoc]

theorem round_runs (hr : Function.Injective r) {M c W : ℕ} {P : ℕ → ℕ → ℤ} {s : Store K}
    (hs : Frame r M c W (pTable M c W P) s) {w : List ℕ} (hw : w.length = c+M)
    (hd : ∀ d ∈ w, d < 2) (hD : s (r .D) = ulist w)
    (h0 : ∀ x ∈ [Reg.Ds,.Cb,.Q,.Cols,.Rows,.Free,.Nc,.Nr,.Cols',.Rows',.Free',.det .tab,
      .det .size], s (r x) = []) :
    RunsLE (round r) s (s[r .Bad ↦ unary (roundBad W P c M w) ++ s (r .Bad)])
      (roundCost M c W) :=
  (round_exact hr hs hw hd hD h0).le (roundTicks_le W P hw hd)

def minorsCharge (M c : ℕ) (price : List ℕ → ℕ) :=
  1 + (2*c+2) + (2*M+2) + (2*(c+M)+2+((c+M)*(2*(2-1)+4)+1)) +
    sweepTicks 2 (c+M) price +
    ((ulist (unrank 2 (c+M) (2^(c+M)-1))).length+1) + 2 + (c+M+1)

def minorsTicks (M c W : ℕ) (P : ℕ → ℕ → ℤ) :=
  minorsCharge M c (roundTicks M c W P)

theorem minorsTicks_le (M c W : ℕ) (P : ℕ → ℕ → ℤ) :
    minorsTicks M c W P ≤ minorsCost M c W := by
  have sweep := sweepTicks_le (cost := roundTicks M c W P) (cap := roundCost M c W)
    (pow_pos (by decide : 0 < 2) (c+M)) (fun _ hw hd => roundTicks_le W P hw hd)
  have lD : (ulist (unrank 2 (c+M) (2^(c+M)-1))).length ≤ (c+M)*(1+1) := by
    refine (length_ulist_le (L := 1) fun a ha => ?_).trans (by rw [length_unrank])
    have := unrank_lt (b := 2) (by norm_num) _ _ a ha
    omega
  unfold minorsTicks minorsCharge minorsCost
  omega

theorem minors_exact (hr : Function.Injective r) {M c W : ℕ} {P : ℕ → ℕ → ℤ} {s : Store K}
    (hs : Frame r M c W (pTable M c W P) s)
    (h0 : ∀ x ∈ [Reg.D,.B,.L,.Ds,.Cb,.Q,.Cols,.Rows,.Free,.Nc,.Nr,.Cols',.Rows',.Free',
      .det .tab,.det .size], s (r x) = []) :
    Runs (minors r) s (s[r .Bad ↦ unary (minorsBad W P c M) ++ s (r .Bad)])
      (minorsTicks M c W P) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  have z := hs.empty
  have zD := h0 .D (by simp)
  have zB := h0 .B (by simp)
  have zL := h0 .L (by simp)
  have zT := z .T (by decide)
  have zE := z .E (by decide)
  have zF := z .F (by decide)
  have c1 : Runs (put (r .B) true) s (s[r .B ↦ unary 1]) 1 :=
    (put_runs (r .B) true s).congr (by rw [zB]; rfl) rfl
  have c2 : Runs (copyAll (r .Cn) (r .L) (r .T)) (s[r .B ↦ unary 1])
      (s[r .B ↦ unary 1][r .L ↦ unary c]) (2*c+2) := by
    refine (copyAll_runs (ne (by decide)) (ne (by decide)) (ne (by decide))
      (by simp [hr',zT])).congr ?_ ?_
    · simp [hr',hs.cn,zL]
    · simp [hr',hs.cn]
  have c3 : Runs (copyAll (r .Mz) (r .L) (r .T)) (s[r .B ↦ unary 1][r .L ↦ unary c])
      (s[r .B ↦ unary 1][r .L ↦ unary (c+M)]) (2*M+2) := by
    refine (copyAll_runs (ne (by decide)) (ne (by decide)) (ne (by decide))
      (by simp [hr',zT])).congr ?_ ?_
    · have : unary M ++ unary c = unary (c+M) := by rw [← unary_add,Nat.add_comm]
      simp [hr',hs.mz,this]
    · simp [hr',hs.mz]
  have c4 := Odometer.start_runs (D := r .D) (E := r .E) (B := r .B) (T := r .T) (F := r .F)
    (M := r .L) ⟨ne (by decide),ne (by decide),ne (by decide),ne (by decide),ne (by decide),
      ne (by decide),ne (by decide),ne (by decide),ne (by decide),ne (by decide)⟩
    (ne (by decide)) (ne (by decide)) (b := 2) (by norm_num) (c+M)
    (s := s[r .B ↦ unary 1][r .L ↦ unary (c+M)]) (by simp) (by simp [hr',zE]) (by simp [hr'])
    (by simp [hr',zT])
  let G : ℕ → Store K := fun j =>
    s[r .B ↦ unary 1][r .L ↦ unary (c+M)]
      [r .D ↦ ulist (unrank 2 (c+M) (2^(c+M)-1-(j % 2^(c+M))))]
      [r .Bad ↦ unary (∑ i ∈ Finset.range j, roundBad W P c M (unrank 2 (c+M) (2^(c+M)-1-i))) ++
        s (r .Bad)]
  have hG : ∀ j, Frame r M c W (pTable M c W P) (G j) := fun j =>
    (((hs.update hr (by decide) _).update hr (by decide) _).update hr (by decide) _).update hr
      (by decide) _
  have hpos : 0 < 2^(c+M) := pow_pos (by norm_num) _
  have c5 := sweep_exact (D := r .D) (E := r .E) (B := r .B) (T := r .T) (F := r .F)
    (p := round r) (b := 2) (m := c+M) (cost := roundTicks M c W P)
    ⟨ne (by decide),ne (by decide),ne (by decide),ne (by decide),ne (by decide),
      ne (by decide),ne (by decide),ne (by decide),ne (by decide),ne (by decide)⟩ hpos G
    (fun j hj => by simp [G,hr',Nat.mod_eq_of_lt hj])
    (by simp [G,hr'])
    (fun j _ => by simp [G,hr',zE]) (fun j _ => by simp [G,hr'])
    (fun j _ => by simp [G,hr',zT]) (fun j _ => by simp [G,hr',zF])
    (fun j hj => by
      have f := round_exact hr (hG j) (W := W) (P := P)
        (w := unrank 2 (c+M) (2^(c+M)-1-j)) (length_unrank _ _ _)
        (unrank_lt (by norm_num) _ _) (by simp [G,hr',Nat.mod_eq_of_lt hj])
        (fun x hx => by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
          rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;>
            simp [G,hr',h0])
      refine f.congr ?_ rfl
      have es : unary (roundBad W P c M (unrank 2 (c+M) (2^(c+M)-1-j))) ++
          (unary (∑ i ∈ Finset.range j, roundBad W P c M (unrank 2 (c+M) (2^(c+M)-1-i))) ++
            s (r .Bad)) =
          unary (∑ i ∈ Finset.range (j+1), roundBad W P c M (unrank 2 (c+M) (2^(c+M)-1-i))) ++
            s (r .Bad) := by
        rw [unary_append_unary,Finset.sum_range_succ]
      funext k
      simp only [G]
      chain_at k [r .B,r .L,r .D,r .Bad])
  have g0 : s[r .B ↦ unary 1][r .L ↦ unary (c+M)][r .D ↦ ulist (unrank 2 (c+M) (2^(c+M)-1)) ++
      (s[r .B ↦ unary 1][r .L ↦ unary (c+M)]) (r .D)] = G 0 := by
    funext k
    simp only [G,Finset.range_zero,Finset.sum_empty,unary_zero,List.nil_append,Nat.zero_mod,
      Nat.sub_zero]
    chain_at k [r .B,r .L,r .D,r .Bad]
  rw [g0] at c4
  have d1 := dropAll_eq (A := r .D) (ulist (unrank 2 (c+M) (2^(c+M)-1)))
    (s := G (2^(c+M))) (by simp [G,hr'])
  have d2 := dropAll_eq (A := r .B) (unary 1) (s := (G (2^(c+M)))[r .D ↦ []]) (by simp [G,hr'])
  have d3 := dropAll_eq (A := r .L) (unary (c+M)) (s := (G (2^(c+M)))[r .D ↦ []][r .B ↦ []])
    (by simp [G,hr'])
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (d1.seq (d2.seq d3))))))).congr ?_ ?_
  · funext k
    simp only [G,minorsBad]
    chain_at k [r .B,r .L,r .D,r .Bad]
  · simp only [length_unary,minorsTicks,minorsCharge]
    omega

theorem minors_runs (hr : Function.Injective r) {M c W : ℕ} {P : ℕ → ℕ → ℤ} {s : Store K}
    (hs : Frame r M c W (pTable M c W P) s)
    (h0 : ∀ x ∈ [Reg.D,.B,.L,.Ds,.Cb,.Q,.Cols,.Rows,.Free,.Nc,.Nr,.Cols',.Rows',.Free',
      .det .tab,.det .size], s (r x) = []) :
    RunsLE (minors r) s (s[r .Bad ↦ unary (minorsBad W P c M) ++ s (r .Bad)])
      (minorsCost M c W) :=
  (minors_exact hr hs h0).le (minorsTicks_le M c W P)

end HasseCounting.Stack.Minor
