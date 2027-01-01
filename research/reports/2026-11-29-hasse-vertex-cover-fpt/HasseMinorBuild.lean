import HasseDeterminant

/-! One minor test on stacks. An integer matrix with `M` rows and `c` columns
lies column by column as a record table. Given lists of selected column bases
and rows, a double loop reads the selected entries and pushes them onto the
table of the determinant flow, which then holds the submatrix in its own
layout. For an augmented minor a column of ones is pushed first and an extra
row is put on top of the row list. The determinant flow runs, a loop counts the
one bits of the resulting word, and a failure is counted when there is none. -/
namespace HasseCounting.Stack.Minor
open Odometer Arith Routines Records

/-! ### Tables and submatrices -/

/-- The records of an `M` by `c` matrix at width `W+1`, column by column: record
`p*M+q` holds the entry in row `q` and column `p`. -/
def pTable (M c W : ℕ) (P : ℕ → ℕ → ℤ) : List (List Bool) :=
  (List.range (c*M)).map fun a => enc (W+1) (P (a % M) (a / M))

theorem length_pTable (M c W : ℕ) (P : ℕ → ℕ → ℤ) : (pTable M c W P).length = c*M := by
  simp [pTable]

theorem pTable_width (M c W : ℕ) (P : ℕ → ℕ → ℤ) : ∀ x ∈ pTable M c W P, x.length = W+1 := by
  intro x hx
  obtain ⟨a,-,rfl⟩ := List.mem_map.mp hx
  exact enc_length _ _

theorem place_lt {M c p q : ℕ} (hp : p < c) (hq : q < M) : p*M+q < c*M := by
  have : p*M + M ≤ c*M := by
    have := Nat.mul_le_mul_right M (show p+1 ≤ c by omega)
    rwa [Nat.succ_mul] at this
  omega

theorem pTable_get {M c W : ℕ} {P : ℕ → ℕ → ℤ} {p q : ℕ} (hp : p < c) (hq : q < M) :
    (pTable M c W P).getD (p*M+q) [] = enc (W+1) (P q p) := by
  have hM : 0 < M := by omega
  have e1 : (p*M+q) % M = q := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hq]
  have e2 : (p*M+q) / M = p := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hM,Nat.div_eq_of_lt hq,Nat.zero_add]
  rw [List.getD_eq_getElem _ _ (by rw [length_pTable]; exact place_lt hp hq)]
  simp only [pTable,List.getElem_map,List.getElem_range,e1,e2]

/-- The words pushed by the double loop, in the order of the pushes: for each
column base `b`, the records `b+q` for the rows `q`. -/
def entries (tbl : List (List Bool)) (cb rs : List ℕ) : List (List Bool) :=
  cb.flatMap fun b => rs.map fun q => tbl.getD (b+q) []

theorem range_mul_map {α : Type*} (n k : ℕ) (f : ℕ → α) :
    (List.range (k*n)).map f =
      (List.range k).flatMap fun i => (List.range n).map fun d => f (i*n+d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,List.range_add,List.map_append,ih,List.range_succ,List.flatMap_append,
      List.flatMap_singleton,List.map_map]
    rfl

/-- The records of a square matrix, column by column. -/
theorem records_cols (n W : ℕ) (A : ℕ → ℕ → ℤ) :
    Det.records n W A = (List.range n).flatMap fun i =>
      (List.range n).map fun d => enc (W+1) (A d i) := by
  rw [Det.records,range_mul_map]
  refine List.flatMap_congr fun i hi => List.map_congr_left fun d hd => ?_
  have hd' : d < n := List.mem_range.mp hd
  have hn : 0 < n := by omega
  have e1 : (i*n+d) % n = d := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hd']
  have e2 : (i*n+d) / n = i := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hn,Nat.div_eq_of_lt hd',Nat.zero_add]
  rw [e1,e2]

theorem map_getD_range {α : Type*} (l : List α) (a : α) :
    (List.range l.length).map (fun i => l.getD i a) = l := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map,List.getElem_range,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2]
  rfl

/-- The pushes for column indices `ps` and rows `qs`, both in increasing order of
pushing reversed, read back as the columns of the submatrix. -/
theorem entries_reverse {M c W : ℕ} {P : ℕ → ℕ → ℤ} {ps qs : List ℕ} (hp : ∀ p ∈ ps, p < c)
    (hq : ∀ q ∈ qs, q < M) :
    (entries (pTable M c W P) (ps.map (· * M)).reverse qs.reverse).reverse =
      ps.flatMap fun p => qs.map fun q => enc (W+1) (P q p) := by
  rw [entries,List.reverse_flatMap,List.reverse_reverse,List.flatMap_map]
  refine List.flatMap_congr fun p hp' => ?_
  simp only [Function.comp_apply,List.map_reverse,List.reverse_reverse]
  exact List.map_congr_left fun q hq' => pTable_get (hp p hp') (hq q hq')

/-- The submatrix on rows `qs` and columns `ps`. -/
def sub (P : ℕ → ℕ → ℤ) (qs ps : List ℕ) (d i : ℕ) : ℤ := P (qs.getD d 0) (ps.getD i 0)

/-- The augmented submatrix: the rows `qs` and then `k`, the columns `ps` and then
a column of ones. -/
def augSub (P : ℕ → ℕ → ℤ) (qs ps : List ℕ) (k : ℕ) (d i : ℕ) : ℤ :=
  if i = ps.length then 1 else P ((qs ++ [k]).getD d 0) (ps.getD i 0)

theorem raw_table {M c W : ℕ} {P : ℕ → ℕ → ℤ} {ps qs : List ℕ} (hl : qs.length = ps.length)
    (hp : ∀ p ∈ ps, p < c) (hq : ∀ q ∈ qs, q < M) :
    (entries (pTable M c W P) (ps.map (· * M)).reverse qs.reverse).reverse =
      Det.records ps.length W (sub P qs ps) := by
  rw [entries_reverse hp hq,records_cols]
  conv_lhs => rw [← map_getD_range ps 0]
  rw [List.flatMap_map]
  refine List.flatMap_congr fun i hi => ?_
  conv_lhs => rw [← map_getD_range qs 0]
  rw [List.map_map,hl]
  rfl

theorem aug_table {M c W : ℕ} {P : ℕ → ℕ → ℤ} {ps qs : List ℕ} {k : ℕ}
    (hl : qs.length = ps.length) (hp : ∀ p ∈ ps, p < c) (hq : ∀ q ∈ qs, q < M) (hk : k < M) :
    (entries (pTable M c W P) (ps.map (· * M)).reverse (k :: qs.reverse)).reverse ++
        List.replicate (ps.length+1) (enc (W+1) 1) =
      Det.records (ps.length+1) W (augSub P qs ps k) := by
  have hq' : ∀ q ∈ qs ++ [k], q < M := by
    intro q h
    rcases List.mem_append.mp h with h | h
    · exact hq q h
    · simp only [List.mem_singleton] at h
      omega
  have e : k :: qs.reverse = (qs ++ [k]).reverse := by simp
  have split : ∀ (n : ℕ) (g : ℕ → List (List Bool)),
      (List.range (n+1)).flatMap g = (List.range n).flatMap g ++ g n := fun n g => by
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
  rw [e,entries_reverse hp hq',records_cols,split]
  congr 1
  · conv_lhs => rw [← map_getD_range ps 0]
    rw [List.flatMap_map]
    refine List.flatMap_congr fun i hi => ?_
    have hi' : i ≠ ps.length := (List.mem_range.mp hi).ne
    conv_lhs => rw [← map_getD_range (qs ++ [k]) 0]
    rw [List.map_map,List.length_append,List.length_singleton,hl]
    refine List.map_congr_left fun d _ => ?_
    simp [augSub,hi']
  · simp [augSub,List.map_const']

/-! ### The register file -/

/-- Stacks of the minor flows: the odometer (`D` to `F`) and the length `L` of its
tuples, the walk over a tuple (`Ds` to `Cn'`), the selected column bases, rows
and free rows with their counts and restore stacks, the comparison scratch, the
matrix table, the zero test, the failure count, and the stacks of the
determinant flow. -/
inductive Reg
  | D | E | B | T | F | L
  | Ds | Cb | Q | Mz | Mz' | Cn | Cn'
  | Cols | Rows | Free | Nc | Nr | Nr'
  | Cols' | Rows' | Free'
  | X | Y | R | Ptab | Z | Bad
  | det (x : Det.Reg)
  deriving DecidableEq

/-- The failure count of a determinant word: one when the word has no one bit. -/
def bad (W : ℕ) (x : ℤ) : ℕ := if (enc (W+1) x).count true = 0 then 1 else 0

variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

variable (r : Reg → K)

/-- The wiring that reads the matrix table, with the scratch of the determinant
flow and its table as the output stack. -/
def ptbl : Arith.Table K :=
  ⟨r .Ptab,r (.det .idx),r (.det .wid),r (.det .cnt),r (.det .buf),r (.det .tmp),r (.det .tab)⟩

/-- The stacks that may hold data between the steps of the minor flows. -/
def live : List Reg :=
  [.D,.B,.L,.Ds,.Cb,.Q,.Cols,.Rows,.Free,.Nc,.Nr,.Cols',.Rows',.Free',.Bad,.det .tab,.det .size]

/-- The fixed stacks: the numbers of rows and columns, the width of the
determinant flow and the matrix table. Every stack outside these and the live
ones is empty. -/
structure Frame (M c W : ℕ) (tbl : List (List Bool)) (s : Store K) : Prop where
  mz : s (r .Mz) = unary M
  cn : s (r .Cn) = unary c
  wid : s (r (.det .wid)) = unary (W+1)
  ptab : s (r .Ptab) = tbl.flatten
  empty : ∀ x, x ∉ [Reg.Mz,.Cn,.det .wid,.Ptab] ++ live → s (r x) = []

/-! ### Flows -/

/-- Push the matrix entry for the column base on top of `Cols` and the row on top
of `Rows` onto the determinant table, and move the row to `Rows'`. -/
def entryStep : Flow K :=
  .seq (peekRun (r .Cols) (r (.det .idx)) (r .T)) (.seq (peekRun (r .Rows) (r (.det .idx)) (r .T))
    (.seq (readFlow (ptbl r)) (transferRun (r .Rows) (r .Rows') (r .T))))

/-- Push the entries of the column base on top of `Cols` for every row, restore the
rows and move the column base to `Cols'`. -/
def columnStep : Flow K :=
  .seq (.loop (peekCode (r .Rows)) (entryStep r))
    (.seq (transferAll (r .Rows') (r .Rows) (r .T)) (transferRun (r .Cols) (r .Cols') (r .T)))

/-- Push the entries of every selected column and row, and restore the columns. -/
def build : Flow K :=
  .seq (.loop (peekCode (r .Cols)) (columnStep r)) (transferAll (r .Cols') (r .Cols) (r .T))

/-- Push the word of one onto the determinant table. -/
def pushOne : Flow K :=
  .seq (zeroWord (r (.det .wid)) (r (.det .W')) (r (.det .tab)))
    (.seq (drop (r (.det .tab))) (put (r (.det .tab)) true))

/-- Push a column of ones, one more than the selected rows. -/
def constCol : Flow K := .seq (pushOne r) (times (r .Nr) (r .Nr') (pushOne r))

/-- Pop a bit of `A`, marking `Z` on a one. -/
def onesCode (A Z : K) : Code K Bool := .take A fun
  | some true => .put Z true (.jump true)
  | some false => .jump true
  | none => .jump false

/-- Empty `A`, pushing a mark on `Z` for every one bit. -/
def countOnes (A Z : K) : Flow K := .loop (onesCode A Z) .nop

/-- Run the determinant flow on the table, count a failure when the determinant
word is zero, and clear the table and its size. -/
def check : Flow K :=
  .seq (Det.detFlow (r ∘ Reg.det)) (.seq (countOnes (r (.det .acc)) (r .Z))
    (.seq (.test (emptyCode (r .Z)) (put (r .Bad) true) .nop)
      (.seq (dropAll (r .Z)) (.seq (dropAll (r (.det .tab))) (dropAll (r (.det .size)))))))

/-- The raw minor of the selected rows and columns, unless no column is selected. -/
def rawTest : Flow K :=
  .test (emptyCode (r .Cols)) .nop
    (.seq (build r) (.seq (copyAll (r .Nr) (r (.det .size)) (r .T)) (check r)))

/-- The augmented minor with the free row on top of `Free` as the extra row; the
free row moves to `Free'`. -/
def augTest : Flow K :=
  .seq (put (r .Rows) false) (.seq (peekRun (r .Free) (r .Rows) (r .T))
    (.seq (constCol r) (.seq (build r) (.seq (copyAll (r .Nr) (r (.det .size)) (r .T))
      (.seq (put (r (.det .size)) true) (.seq (check r)
        (.seq (dropRun (r .Rows)) (transferRun (r .Free) (r .Free') (r .T)))))))))

/-- The augmented minors for every free row, which are restored. -/
def augTests : Flow K :=
  .seq (.loop (peekCode (r .Free)) (augTest r)) (transferAll (r .Free') (r .Free) (r .T))

/-! ### Costs -/

/-- Bounds on the steps of a build from a table of `L` records of width `W+1`. -/
def entryCost (L W : ℕ) : ℕ := 2*L+3 + (2*L+3) + readCost L (W+1) + (2*L+3)

def columnCost (n L W : ℕ) : ℕ := n*(entryCost L W + 1) + 1 + (n*(2*L+4)+1) + (2*L+3)

def buildCost (nc nr L W : ℕ) : ℕ := nc*(columnCost nr L W + 1) + 1 + (nc*(2*L+4)+1)

def checkCost (n W : ℕ) : ℕ :=
  Det.detCost n W + (W+2) + 2 + (W+2) + (n*n*(W+1)+1) + (n+1)

/-! ### Stores -/

variable {r}

omit [DecidableEq K] in
theorem nodup_regs (hr : Function.Injective r) {l : List Reg} (h : l.Nodup) : (l.map r).Nodup :=
  h.map hr

theorem det_injective : Function.Injective Reg.det := fun _ _ h => Reg.det.inj h

theorem Frame.update (hr : Function.Injective r) {M c W : ℕ} {tbl : List (List Bool)}
    {s : Store K} (hs : Frame r M c W tbl s) {x : Reg} (hx : x ∈ live) (v : List Bool) :
    Frame r M c W tbl (s[r x ↦ v]) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have h1 : Reg.Mz ≠ x := by rintro rfl; revert hx; decide
  have h2 : Reg.Cn ≠ x := by rintro rfl; revert hx; decide
  have h3 : Reg.det .wid ≠ x := by rintro rfl; revert hx; decide
  have h4 : Reg.Ptab ≠ x := by rintro rfl; revert hx; decide
  refine ⟨by simp [hr',h1,hs.mz],by simp [hr',h2,hs.cn],by simp [hr',h3,hs.wid],
    by simp [hr',h4,hs.ptab],fun y hy => ?_⟩
  have : y ≠ x := by
    rintro rfl
    exact hy (List.mem_append_right _ hx)
  simp [hr',this,hs.empty y hy]

omit [DecidableEq K] in
/-- A frame with a table and its size on the determinant stacks is a frame of the
determinant flow. -/
theorem Frame.det {M c W : ℕ} {tbl : List (List Bool)} {s : Store K} (hs : Frame r M c W tbl s)
    {n : ℕ} {A : ℕ → ℕ → ℤ} (hn : s (r (.det .size)) = unary n)
    (ht : s (r (.det .tab)) = (Det.records n W A).flatten) :
    Det.Frame (r ∘ Reg.det) n W A s ∧
      ∀ x ∈ [Det.Reg.D,.B,.acc,.prod,.P,.base,.Bad], s ((r ∘ Reg.det) x) = [] := by
  refine ⟨⟨hn,hs.wid,ht,fun x hx => hs.empty _ ?_⟩,fun x hx => hs.empty _ ?_⟩
  · revert hx
    cases x <;> decide
  · revert hx
    cases x <;> decide

/-- The stores of a column step after `j` rows. -/
def rowStage (r : Reg → K) (s : Store K) (tbl : List (List Bool)) (b : ℕ) (rs : List ℕ) (j : ℕ) :
    Store K :=
  s[r .Rows ↦ ulist (rs.drop j)][r .Rows' ↦ ulist (rs.take j).reverse]
    [r (.det .tab) ↦ ((rs.take j).map fun q => tbl.getD (b+q) List.nil).reverse.flatten ++
      s (r (.det .tab))]

/-- The stores of a build after `i` columns. -/
def colStage (r : Reg → K) (s : Store K) (tbl : List (List Bool)) (cb rs : List ℕ) (i : ℕ) :
    Store K :=
  s[r .Cols ↦ ulist (cb.drop i)][r .Cols' ↦ ulist (cb.take i).reverse]
    [r (.det .tab) ↦ (entries tbl (cb.take i) rs).reverse.flatten ++ s (r (.det .tab))]

theorem take_succ_reverse {l : List ℕ} {i : ℕ} (h : i < l.length) :
    ulist (l.take (i+1)).reverse = unary l[i] ++ false :: ulist (l.take i).reverse := by
  rw [List.take_succ_eq_append_getElem h,List.reverse_append]
  rfl

theorem transfer_cost {l : List ℕ} {L : ℕ} (h : ∀ a ∈ l, a ≤ L) :
    (l.map fun a => 2*a+4).sum ≤ l.length*(2*L+4) := by
  have := List.sum_le_length_nsmul (l.map fun a => 2*a+4) (2*L+4) fun y hy => by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    have := h a ha
    omega
  simpa using this

/-! ### Runs -/

theorem entryStep_runs (hr : Function.Injective r) {M c W : ℕ} {tbl : List (List Bool)}
    {s : Store K} (hs : Frame r M c W tbl s) (hw : ∀ x ∈ tbl, x.length = W+1) {b q : ℕ}
    {cr rr : List Bool} (hbq : b+q < tbl.length) (hC : s (r .Cols) = unary b ++ false :: cr)
    (hR : s (r .Rows) = unary q ++ false :: rr) :
    Runs (entryStep r) s
      (s[r .Rows ↦ rr][r .Rows' ↦ unary q ++ false :: s (r .Rows')]
        [r (.det .tab) ↦ tbl.getD (b+q) List.nil ++ s (r (.det .tab))])
      (2*b+3 + (2*q+3) + readCost (q+b) (W+1) + (2*q+3)) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  have z := hs.empty
  have c1 : Runs (peekRun (r .Cols) (r (.det .idx)) (r .T)) s (s[r (.det .idx) ↦ unary b])
      (2*b+3) := by
    refine (peekRun_runs (ne (by decide)) (ne (by decide)) (ne (by decide)) hC
      (z .T (by decide))).congr ?_ rfl
    rw [z (.det .idx) (by decide),List.append_nil]
  have c2 : Runs (peekRun (r .Rows) (r (.det .idx)) (r .T)) (s[r (.det .idx) ↦ unary b])
      (s[r (.det .idx) ↦ unary (q+b)]) (2*q+3) := by
    refine (peekRun_runs (ne (by decide)) (ne (by decide)) (ne (by decide)) (r := rr)
      (by simp [hr',hR]) (by simp [hr',z .T (by decide)])).congr ?_ rfl
    simp [unary_add]
  have hi : q+b < tbl.length := by omega
  have e : tbl.getD (b+q) List.nil = tbl[q+b] := by
    rw [Nat.add_comm,List.getD_eq_getElem]
  have c3 : Runs (readFlow (ptbl r)) (s[r (.det .idx) ↦ unary (q+b)])
      (s[r (.det .tab) ↦ tbl.getD (b+q) List.nil ++ s (r (.det .tab))]) (readCost (q+b) (W+1)) := by
    refine (readFlow_runs (ptbl r)
      (nodup_regs hr (l := [.Ptab,.det .idx,.det .wid,.det .cnt,.det .buf,.det .tmp,.det .tab])
        (by decide)) (W+1) tbl hw (q+b) hi (by simp [ptbl,hr',hs.ptab]) (by simp [ptbl])
      (by simp [ptbl,hr',hs.wid]) (by simp [ptbl,hr',z (.det .cnt) (by decide)])
      (by simp [ptbl,hr',z (.det .buf) (by decide)])
      (by simp [ptbl,hr',z (.det .tmp) (by decide)])).congr ?_ rfl
    rw [e]
    have zi := z (.det .idx) (by decide)
    funext k
    simp only [ptbl]
    chain_at k [r (.det .idx),r (.det .tab)]
  have c4 : Runs (transferRun (r .Rows) (r .Rows') (r .T))
      (s[r (.det .tab) ↦ tbl.getD (b+q) List.nil ++ s (r (.det .tab))])
      ((s[r (.det .tab) ↦ tbl.getD (b+q) List.nil ++ s (r (.det .tab))])[r .Rows ↦ rr]
        [r .Rows' ↦ unary q ++ false :: s (r .Rows')]) (2*q+3) := by
    refine (transferRun_runs (ne (by decide)) (ne (by decide)) (ne (by decide)) (r := rr)
      (by simp [hr',hR]) (by simp [hr',z .T (by decide)])).congr ?_ rfl
    simp [hr']
  refine (c1.seq (c2.seq (c3.seq c4))).congr ?_ (by omega)
  funext k
  chain_at k [r .Rows,r .Rows',r (.det .tab)]

/-- Read a list, testing once per element and once at the end, then
transfer the reversed list back to its original stack. -/
def scanTicks (f : ℕ → ℕ) (xs : List ℕ) :=
  ((∑ i ∈ Finset.range xs.length, (f (xs.getD i 0) + 1)) + 1) +
    ((xs.reverse.map fun a => 2*a+4).sum + 1)

theorem scanTicks_le {f : ℕ → ℕ} {xs : List ℕ} {L b : ℕ}
    (hx : ∀ x ∈ xs, x ≤ L) (hf : ∀ x ∈ xs, f x ≤ b) :
    scanTicks f xs ≤ xs.length*(b+1) + 1 + (xs.length*(2*L+4)+1) := by
  have steps : (∑ i ∈ Finset.range xs.length, (f (xs.getD i 0) + 1)) ≤
      ∑ _i ∈ Finset.range xs.length, (b+1) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h := Finset.mem_range.mp hi
    rw [List.getD_eq_getElem _ _ h]
    exact Nat.add_le_add_right (hf _ (List.getElem_mem h)) 1
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at steps
  have back := transfer_cost (l := xs.reverse) (L := L) fun a ha => hx a (List.mem_reverse.mp ha)
  rw [List.length_reverse] at back
  unfold scanTicks
  omega

def entryTicks (W b q : ℕ) :=
  2*b+3 + (2*q+3) + readCost (q+b) (W+1) + (2*q+3)

def columnTicks (W : ℕ) (rs : List ℕ) (b : ℕ) :=
  scanTicks (entryTicks W b) rs + (2*b+3)

def buildTicks (W : ℕ) (cb rs : List ℕ) :=
  scanTicks (columnTicks W rs) cb

theorem columnTicks_le (W : ℕ) {rs : List ℕ} {b L : ℕ}
    (hb : b ≤ L) (hbq : ∀ q ∈ rs, b+q < L) :
    columnTicks W rs b ≤ columnCost rs.length L W := by
  have steps := scanTicks_le (f := entryTicks W b) (xs := rs) (L := L) (b := entryCost L W)
    (fun q hq => (Nat.le_add_left _ _).trans (hbq q hq).le)
    (fun q hq => by
      have := hbq q hq
      have h1 := Det.readCost_mono (show q+b ≤ L by omega) (W+1)
      unfold entryTicks entryCost
      omega)
  unfold columnTicks columnCost
  omega

theorem buildTicks_le (W : ℕ) {cb rs : List ℕ} {L : ℕ}
    (hb : ∀ b ∈ cb, b ≤ L) (hbq : ∀ b ∈ cb, ∀ q ∈ rs, b+q < L) :
    buildTicks W cb rs ≤ buildCost cb.length rs.length L W :=
  scanTicks_le (f := columnTicks W rs) (b := columnCost rs.length L W) hb
    (fun b h => columnTicks_le W (hb b h) (hbq b h))

theorem columnStep_exact (hr : Function.Injective r) {M c W : ℕ} {tbl : List (List Bool)}
    {s : Store K} (hs : Frame r M c W tbl s) (hw : ∀ x ∈ tbl, x.length = W+1) {b : ℕ}
    {cr : List Bool} {rs : List ℕ} (hbq : ∀ q ∈ rs, b+q < tbl.length)
    (hC : s (r .Cols) = unary b ++ false :: cr) (hR : s (r .Rows) = ulist rs)
    (hR' : s (r .Rows') = []) :
    Runs (columnStep r) s
      (s[r .Cols ↦ cr][r .Cols' ↦ unary b ++ false :: s (r .Cols')]
        [r (.det .tab) ↦ (rs.map fun q => tbl.getD (b+q) List.nil).reverse.flatten ++
          s (r (.det .tab))])
      (columnTicks W rs b) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  have hS : ∀ j, Frame r M c W tbl (rowStage r s tbl b rs j) := fun j =>
    ((hs.update hr (by decide) _).update hr (by decide) _).update hr (by decide) _
  have hRj : ∀ j (hj : j < rs.length), rowStage r s tbl b rs j (r .Rows) =
      ulist (rs[j] :: rs.drop (j+1)) := fun j hj => by
    rw [← List.drop_eq_getElem_cons]
    simp [rowStage,hr']
  have h0 : rowStage r s tbl b rs 0 = s := by
    funext k
    simp only [rowStage,List.drop_zero,List.take_zero,List.reverse_nil,List.map_nil,
      List.flatten_nil,List.nil_append]
    chain_at k [r .Rows,r .Rows',r (.det .tab)]
  have loop := Runs.loop_of (c := peekCode (r .Rows)) (p := entryStep r) rs.length
    (rowStage r s tbl b rs) (rowStage r s tbl b rs) (fun j => entryTicks W b (rs.getD j 0))
    (fun j hj => Det.peekCode_cons (hRj j hj))
    (fun j hj => by
      have hq := hbq _ (List.getElem_mem hj)
      have f := entryStep_runs hr (hS j) hw (cr := cr) (rr := ulist (rs.drop (j+1))) hq
        (by simp [rowStage,hr',hC]) (by rw [hRj j hj]; rfl)
      refine f.congr ?_ ?_
      · have e2 : ((rs.take (j+1)).map fun q => tbl.getD (b+q) List.nil).reverse.flatten =
            tbl.getD (b+rs[j]) List.nil ++ ((rs.take j).map fun q => tbl.getD (b+q) List.nil).reverse.flatten := by
          rw [List.take_succ_eq_append_getElem hj]
          simp only [List.map_append,List.map_cons,List.map_nil,List.reverse_append,
            List.reverse_cons,List.reverse_nil,List.nil_append,List.flatten_append,
            List.flatten_cons,List.flatten_nil,List.append_nil]
        have e1 := take_succ_reverse hj
        funext k
        simp only [rowStage,e1,e2,List.append_assoc]
        chain_at k [r .Rows,r .Rows',r (.det .tab)]
      · rw [List.getD_eq_getElem _ _ hj,entryTicks])
    (Det.peekCode_nil (by simp [rowStage,hr']))
  rw [h0] at loop
  have c2 := transferAll_runs (A := r .Rows') (B := r .Rows) (T := r .T) (ne (by decide))
    (ne (by decide)) (ne (by decide)) rs.reverse (s := rowStage r s tbl b rs rs.length)
    (by simp [rowStage,hr']) (by simp [rowStage,hr',hs.empty .T (by decide)])
  have c3 := transferRun_runs (A := r .Cols) (B := r .Cols') (T := r .T) (ne (by decide))
    (ne (by decide)) (ne (by decide)) (a := b) (r := cr)
    (s := (rowStage r s tbl b rs rs.length)[r .Rows' ↦ []][r .Rows ↦ ulist rs.reverse.reverse ++
      rowStage r s tbl b rs rs.length (r .Rows)])
    (by simp [rowStage,hr',hC]) (by simp [rowStage,hr',hs.empty .T (by decide)])
  refine (loop.seq (c2.seq c3)).congr ?_ ?_
  · funext k
    simp only [rowStage,List.take_length,List.drop_length,List.reverse_reverse]
    chain_at k [r .Rows,r .Rows',r (.det .tab),r .Cols,r .Cols']
  · simp only [columnTicks,scanTicks,Nat.add_assoc]

theorem columnStep_runs (hr : Function.Injective r) {M c W : ℕ} {tbl : List (List Bool)}
    {s : Store K} (hs : Frame r M c W tbl s) (hw : ∀ x ∈ tbl, x.length = W+1) {b : ℕ}
    {cr : List Bool} {rs : List ℕ} (hb : b ≤ tbl.length) (hbq : ∀ q ∈ rs, b+q < tbl.length)
    (hC : s (r .Cols) = unary b ++ false :: cr) (hR : s (r .Rows) = ulist rs)
    (hR' : s (r .Rows') = []) :
    RunsLE (columnStep r) s
      (s[r .Cols ↦ cr][r .Cols' ↦ unary b ++ false :: s (r .Cols')]
        [r (.det .tab) ↦ (rs.map fun q => tbl.getD (b+q) List.nil).reverse.flatten ++
          s (r (.det .tab))])
      (columnCost rs.length tbl.length W) :=
  (columnStep_exact hr hs hw hbq hC hR hR').le (columnTicks_le W hb hbq)

theorem build_exact (hr : Function.Injective r) {M c W : ℕ} {tbl : List (List Bool)}
    {s : Store K} (hs : Frame r M c W tbl s) (hw : ∀ x ∈ tbl, x.length = W+1) {cb rs : List ℕ}
    (hbq : ∀ b ∈ cb, ∀ q ∈ rs, b+q < tbl.length)
    (hC : s (r .Cols) = ulist cb) (hC' : s (r .Cols') = []) (hR : s (r .Rows) = ulist rs)
    (hR' : s (r .Rows') = []) :
    Runs (build r) s
      (s[r (.det .tab) ↦ (entries tbl cb rs).reverse.flatten ++ s (r (.det .tab))])
      (buildTicks W cb rs) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  have hS : ∀ i, Frame r M c W tbl (colStage r s tbl cb rs i) := fun i =>
    ((hs.update hr (by decide) _).update hr (by decide) _).update hr (by decide) _
  have hCi : ∀ i (hi : i < cb.length), colStage r s tbl cb rs i (r .Cols) =
      ulist (cb[i] :: cb.drop (i+1)) := fun i hi => by
    rw [← List.drop_eq_getElem_cons]
    simp [colStage,hr']
  have h0 : colStage r s tbl cb rs 0 = s := by
    funext k
    simp only [colStage,List.drop_zero,List.take_zero,List.reverse_nil,entries,List.flatMap_nil,
      List.flatten_nil,List.nil_append]
    chain_at k [r .Cols,r .Cols',r (.det .tab)]
  have loop := Runs.loop_of (c := peekCode (r .Cols)) (p := columnStep r) cb.length
    (colStage r s tbl cb rs) (colStage r s tbl cb rs) (fun i => columnTicks W rs (cb.getD i 0))
    (fun i hi => Det.peekCode_cons (hCi i hi))
    (fun i hi => by
      have f := columnStep_exact hr (hS i) hw (b := cb[i]) (cr := ulist (cb.drop (i+1))) (rs := rs)
        (hbq _ (List.getElem_mem hi)) (by rw [hCi i hi]; rfl)
        (by simp [colStage,hr',hR]) (by simp [colStage,hr',hR'])
      refine f.congr ?_ (by rw [List.getD_eq_getElem _ _ hi])
      have e2 : (entries tbl (cb.take (i+1)) rs).reverse.flatten =
          (rs.map fun q => tbl.getD (cb[i]+q) List.nil).reverse.flatten ++
            (entries tbl (cb.take i) rs).reverse.flatten := by
        rw [List.take_succ_eq_append_getElem hi,entries,List.flatMap_append,List.reverse_append,
          List.flatten_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
        rfl
      have e1 := take_succ_reverse hi
      funext k
      simp only [colStage,e1,e2,List.append_assoc]
      chain_at k [r .Cols,r .Cols',r (.det .tab)])
    (Det.peekCode_nil (by simp [colStage,hr']))
  rw [h0] at loop
  have c2 := transferAll_runs (A := r .Cols') (B := r .Cols) (T := r .T) (ne (by decide))
    (ne (by decide)) (ne (by decide)) cb.reverse (s := colStage r s tbl cb rs cb.length)
    (by simp [colStage,hr']) (by simp [colStage,hr',hs.empty .T (by decide)])
  refine (loop.seq c2).congr ?_ rfl
  funext k
  simp only [colStage,List.take_length,List.drop_length,List.reverse_reverse]
  chain_at k [r .Cols,r .Cols',r (.det .tab)]

theorem build_runs (hr : Function.Injective r) {M c W : ℕ} {tbl : List (List Bool)}
    {s : Store K} (hs : Frame r M c W tbl s) (hw : ∀ x ∈ tbl, x.length = W+1) {cb rs : List ℕ}
    (hb : ∀ b ∈ cb, b ≤ tbl.length) (hbq : ∀ b ∈ cb, ∀ q ∈ rs, b+q < tbl.length)
    (hC : s (r .Cols) = ulist cb) (hC' : s (r .Cols') = []) (hR : s (r .Rows) = ulist rs)
    (hR' : s (r .Rows') = []) :
    RunsLE (build r) s
      (s[r (.det .tab) ↦ (entries tbl cb rs).reverse.flatten ++ s (r (.det .tab))])
      (buildCost cb.length rs.length tbl.length W) :=
  (build_exact hr hs hw hbq hC hC' hR hR').le (buildTicks_le W hb hbq)

theorem pushOne_runs (hr : Function.Injective r) {M c W : ℕ} {tbl : List (List Bool)}
    {s : Store K} (hs : Frame r M c W tbl s) :
    Runs (pushOne r) s (s[r (.det .tab) ↦ enc (W+1) 1 ++ s (r (.det .tab))]) (3*(W+1)+4) := by
  have c1 := zeroWord_runs (nodup_regs hr (l := [.det .wid,.det .W',.det .tab]) (by decide)) (W+1)
    hs.wid (hs.empty (.det .W') (by decide))
  refine (c1.seq ((drop_runs _ _).seq (put_runs _ true _))).congr ?_ (by omega)
  simp [enc_one,List.replicate_succ]

theorem pushOne_avoids (hr : Function.Injective r) {x : Reg}
    (hx : x ∉ [Reg.det .wid,.det .W',.det .tab]) : (pushOne r).Avoids (r x) := by
  have ne : ∀ {a : Reg}, a ∈ [Reg.det .wid,.det .W',.det .tab] → r a ≠ r x :=
    fun ha e => hx (hr e ▸ ha)
  have h1 := ne (a := .det .wid) (by simp)
  have h2 := ne (a := .det .W') (by simp)
  have h3 := ne (a := .det .tab) (by simp)
  simp [pushOne,zeroWord,times,timesCode,moveAll,allCode,put,drop,Flow.Avoids,Code.avoids,h1,h2,
    h3]

theorem constCol_runs (hr : Function.Injective r) {M c W : ℕ} {tbl : List (List Bool)}
    {s : Store K} (hs : Frame r M c W tbl s) {n : ℕ} (hn : s (r .Nr) = unary n) :
    Runs (constCol r) s
      (s[r (.det .tab) ↦ (List.replicate (n+1) (enc (W+1) 1)).flatten ++ s (r (.det .tab))])
      (3*(W+1)+4 + (n*(3*(W+1)+5) + 1 + (n+1))) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  let S : ℕ → Store K := fun j =>
    s[r (.det .tab) ↦ (List.replicate (j+1) (enc (W+1) 1)).flatten ++ s (r (.det .tab))]
  have c1 : Runs (pushOne r) s (S 0) (3*(W+1)+4) := by
    refine (pushOne_runs hr hs).congr ?_ rfl
    simp [S]
  have c2 := times_runs (I := r .Nr) (I' := r .Nr') (fun e => by simp [hr'] at e)
    (pushOne_avoids hr (by decide)) (pushOne_avoids hr (by decide)) n S (fun _ => 3*(W+1)+4)
    fun j _ => by
      refine (pushOne_runs hr (hs.update hr (x := .det .tab) (by decide) _)).congr ?_ rfl
      simp only [S,Function.update_idem,Function.update_self,List.replicate_succ,
        List.flatten_cons,List.append_assoc]
  have e0 : (S 0)[r .Nr ↦ unary n][r .Nr' ↦ []] = S 0 := by
    have z := hs.empty .Nr' (by decide)
    funext k
    simp only [S]
    chain_at k [r (.det .tab),r .Nr,r .Nr']
  have e1 : (S n)[r .Nr ↦ unary n][r .Nr' ↦ []] = S n := by
    have z := hs.empty .Nr' (by decide)
    funext k
    simp only [S]
    chain_at k [r (.det .tab),r .Nr,r .Nr']
  rw [e0,e1] at c2
  refine (c1.seq c2).congr rfl ?_
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul]

theorem countOnes_runs {A Z : K} (hAZ : A ≠ Z) (x : List Bool) {s : Store K} (hA : s A = x) :
    Runs (countOnes A Z) s (s[A ↦ []][Z ↦ unary (x.count true) ++ s Z]) (x.length+1) := by
  induction x generalizing s with
  | nil =>
    refine (Runs.exit (t := s) (by simp [onesCode,execute,hA])).congr ?_ rfl
    funext k
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  | cons b x ih =>
    cases b with
    | true =>
      have e : execute (onesCode A Z) s = (some true,s[A ↦ x][Z ↦ true :: s Z]) := by
        simp [onesCode,execute,hA,Ne.symm hAZ]
      refine (Runs.again e Runs.nop (ih (s := s[A ↦ x][Z ↦ true :: s Z]) (by simp [hAZ]))).congr
        ?_ (by simp only [List.length_cons]; omega)
      have key : unary (x.count true) ++ true :: s Z = unary ((true :: x).count true) ++ s Z := by
        rw [List.count_cons_self,show true :: s Z = unary 1 ++ s Z from rfl,unary_append_unary,
          Nat.add_comm]
      funext k
      by_cases h1 : k = Z
      · subst h1
        simp only [Function.update_self]
        exact key
      · by_cases h2 : k = A
        · subst h2
          simp [hAZ]
        · simp [h1,h2]
    | false =>
      have e : execute (onesCode A Z) s = (some true,s[A ↦ x]) := by
        simp [onesCode,execute,hA]
      refine (Runs.again e Runs.nop (ih (s := s[A ↦ x]) (by simp))).congr ?_
        (by simp only [List.length_cons]; omega)
      funext k
      simp only [Function.update_apply]
      split_ifs <;> simp_all

/-- Count a failure on `Bad` when the unary count on `Z` is zero. -/
theorem flag_exact {Z Bad : K} (n : ℕ) {s : Store K} (hZ : s Z = unary n) :
    Runs (.test (emptyCode Z) (put Bad true) .nop) s
      (s[Bad ↦ unary (if n = 0 then 1 else 0) ++ s Bad]) ((if n = 0 then 1 else 0)+1) := by
  cases n with
  | zero =>
    have e : execute (emptyCode Z) s = (some true,s) := by simp [emptyCode,execute,hZ]
    have h := Runs.yes (p := put Bad true) (q := .nop) e (put_runs Bad true s)
    have e2 : s[Bad ↦ unary (if 0 = 0 then 1 else 0) ++ s Bad] = s[Bad ↦ true :: s Bad] := rfl
    rw [e2]
    exact h
  | succ n =>
    have e : execute (emptyCode Z) s = (some false,s) := by
      have h2 : s[Z ↦ true :: unary n] = s := by
        rw [← unary_succ,← hZ]
        exact Function.update_eq_self Z s
      simp [emptyCode,execute,hZ,unary_succ,h2]
    exact (Runs.no (p := put Bad true) (q := .nop) e Runs.nop).congr (by simp) (by simp)

theorem flag_runs {Z Bad : K} (n : ℕ) {s : Store K} (hZ : s Z = unary n) :
    RunsLE (.test (emptyCode Z) (put Bad true) .nop) s
      (s[Bad ↦ unary (if n = 0 then 1 else 0) ++ s Bad]) 2 := by
  exact (flag_exact (Bad := Bad) n hZ).le (by split <;> decide)

theorem length_flatten_records (n W : ℕ) (A : ℕ → ℕ → ℤ) :
    (Det.records n W A).flatten.length = n*n*(W+1) := by
  rw [List.length_flatten,Det.records,List.map_map]
  have : (List.length ∘ fun a => enc (W+1) (A (a % n) (a / n))) = fun _ => W+1 :=
    funext fun a => enc_length _ _
  rw [this,List.map_const',List.sum_replicate,List.length_range,smul_eq_mul]

/-- Time from the determinant entry through cleanup. The scan reads the
entire word. Its temporary stack needs one drain step per set bit. -/
def checkTicks (n W m : ℕ) (x : ℤ) :=
  m + (W+2) + 1 + 1 + (n*n*(W+1)+1) + (n+1) + (enc (W+1) x).count true + bad W x

theorem checkTicks_le {n W m : ℕ} (hm : m ≤ Det.detCost n W) (x : ℤ) :
    checkTicks n W m x ≤ checkCost n W := by
  have h := List.count_le_length (a := true) (l := enc (W+1) x)
  rw [enc_length] at h
  unfold checkTicks checkCost bad
  split <;> omega

/-- The determinant phase has a size-only clock. The remaining
data dependence consists of one-bit drains and the failure push. -/
theorem check_formula (hr : Function.Injective r) {M c W : ℕ} {tbl : List (List Bool)}
    {s : Store K} (hs : Frame r M c W tbl s) {n : ℕ} (hn : 0 < n) {A : ℕ → ℕ → ℤ}
    (hsz : s (r (.det .size)) = unary n) (ht : s (r (.det .tab)) = (Det.records n W A).flatten) :
    Runs (Det.detFlow (r ∘ Reg.det)) s
      (s[r (.det .acc) ↦ enc (W+1) (Matrix.of fun i j : Fin n => A i j).det]) (Det.detTicks n W) ∧
    Runs (check r) s
      (s[r (.det .tab) ↦ []][r (.det .size) ↦ []]
        [r .Bad ↦ unary (bad W (Matrix.of fun i j : Fin n => A i j).det) ++ s (r .Bad)])
      (checkTicks n W (Det.detTicks n W) (Matrix.of fun i j : Fin n => A i j).det) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  obtain ⟨hD,h0⟩ := hs.det hsz ht
  have za : s (r (.det .acc)) = [] := h0 .acc (by simp)
  have zZ : s (r .Z) = [] := hs.empty .Z (by decide)
  set d := (Matrix.of fun i j : Fin n => A i j).det with hd
  have det := Det.detFlow_exact (hr.comp det_injective) hn hD h0
  simp only [Function.comp_apply] at det
  refine ⟨det, ?_⟩
  have c2 := countOnes_runs (A := r (.det .acc)) (Z := r .Z) (ne (by decide)) (enc (W+1) d)
    (s := s[r (.det .acc) ↦ enc (W+1) d]) (by simp)
  have e2 : (s[r (.det .acc) ↦ enc (W+1) d])[r (.det .acc) ↦ []]
      [r .Z ↦ unary ((enc (W+1) d).count true) ++ (s[r (.det .acc) ↦ enc (W+1) d]) (r .Z)] =
      s[r .Z ↦ unary ((enc (W+1) d).count true)] := by
    funext k
    chain_at k [r (.det .acc),r .Z]
  rw [e2] at c2
  have c3 := flag_exact (Z := r .Z) (Bad := r .Bad) ((enc (W+1) d).count true)
    (s := s[r .Z ↦ unary ((enc (W+1) d).count true)]) (by simp)
  have c4 := dropAll_eq (A := r .Z) (unary ((enc (W+1) d).count true))
    (s := (s[r .Z ↦ unary ((enc (W+1) d).count true)])[r .Bad ↦ unary (if (enc (W+1) d).count
      true = 0 then 1 else 0) ++ (s[r .Z ↦ unary ((enc (W+1) d).count true)]) (r .Bad)])
    (by simp [hr'])
  have c5 := dropAll_eq (A := r (.det .tab)) ((Det.records n W A).flatten)
    (s := ((s[r .Z ↦ unary ((enc (W+1) d).count true)])[r .Bad ↦ unary (if (enc (W+1) d).count
      true = 0 then 1 else 0) ++ (s[r .Z ↦ unary ((enc (W+1) d).count true)]) (r .Bad)])
      [r .Z ↦ []]) (by simp [hr',ht])
  have c6 := dropAll_eq (A := r (.det .size)) (unary n)
    (s := (((s[r .Z ↦ unary ((enc (W+1) d).count true)])[r .Bad ↦ unary (if (enc (W+1) d).count
      true = 0 then 1 else 0) ++ (s[r .Z ↦ unary ((enc (W+1) d).count true)]) (r .Bad)])
      [r .Z ↦ []])[r (.det .tab) ↦ []]) (by simp [hr',hsz])
  refine (det.seq (c2.seq (c3.seq (c4.seq (c5.seq c6))))).congr ?_ ?_
  · funext k
    simp only [bad]
    chain_at k [r .Z,r .Bad,r (.det .tab),r (.det .size)]
  · rw [length_flatten_records,length_unary,length_unary,enc_length]
    unfold checkTicks bad
    omega

/-- Expose the actual time m of the determinant run, including its
odometer. No assumption about the sign or nonvanishing of the word. -/
theorem check_exact (hr : Function.Injective r) {M c W : ℕ} {tbl : List (List Bool)}
    {s : Store K} (hs : Frame r M c W tbl s) {n : ℕ} (hn : 0 < n) {A : ℕ → ℕ → ℤ}
    (hsz : s (r (.det .size)) = unary n) (ht : s (r (.det .tab)) = (Det.records n W A).flatten) :
    ∃ m ≤ Det.detCost n W,
    Runs (Det.detFlow (r ∘ Reg.det)) s
      (s[r (.det .acc) ↦ enc (W+1) (Matrix.of fun i j : Fin n => A i j).det]) m ∧
    Runs (check r) s
      (s[r (.det .tab) ↦ []][r (.det .size) ↦ []]
        [r .Bad ↦ unary (bad W (Matrix.of fun i j : Fin n => A i j).det) ++ s (r .Bad)])
      (checkTicks n W m (Matrix.of fun i j : Fin n => A i j).det) :=
  ⟨Det.detTicks n W, Det.detTicks_le W hn, check_formula hr hs hn hsz ht⟩

theorem check_runs (hr : Function.Injective r) {M c W : ℕ} {tbl : List (List Bool)}
    {s : Store K} (hs : Frame r M c W tbl s) {n : ℕ} (hn : 0 < n) {A : ℕ → ℕ → ℤ}
    (hsz : s (r (.det .size)) = unary n) (ht : s (r (.det .tab)) = (Det.records n W A).flatten) :
    RunsLE (check r) s
      (s[r (.det .tab) ↦ []][r (.det .size) ↦ []]
        [r .Bad ↦ unary (bad W (Matrix.of fun i j : Fin n => A i j).det) ++ s (r .Bad)])
      (checkCost n W) := by
  obtain ⟨_, le, _, run⟩ := check_exact hr hs hn hsz ht
  exact run.le (checkTicks_le le _)

theorem emptyCode_ne {A : K} {s : Store K} (h : s A ≠ []) :
    execute (emptyCode A) s = (some false,s) := by
  obtain ⟨b,l,hl⟩ := List.exists_cons_of_ne_nil h
  have e : s[A ↦ b :: l] = s := by
    rw [← hl]
    exact Function.update_eq_self A s
  simp [emptyCode,execute,hl,e]

theorem ulist_ne_nil {l : List ℕ} (h : l ≠ []) : ulist l ≠ [] := by
  obtain ⟨x,l,rfl⟩ := List.exists_cons_of_ne_nil h
  simp

/-- The failure count of the raw test on rows `qs` and columns `ps`: one when the minor's
word is zero, which for a minor narrower than the word means a zero determinant. -/
def rawBad (W : ℕ) (P : ℕ → ℕ → ℤ) (qs ps : List ℕ) : ℕ :=
  if ps = [] then 0 else bad W (Matrix.of fun i j : Fin ps.length => sub P qs ps i j).det

/-- The failure count of the augmented test with the free row `k`. -/
def augBad (W : ℕ) (P : ℕ → ℕ → ℤ) (qs ps : List ℕ) (k : ℕ) : ℕ :=
  bad W (Matrix.of fun i j : Fin (ps.length+1) => augSub P qs ps k i j).det

/-- A bound on the raw test with `n` selected columns. -/
def rawCost (n M c W : ℕ) : ℕ := buildCost n n (c*M) W + (2*n+2) + checkCost n W + 1

private theorem selected_places {M c : ℕ} {ps rs : List ℕ}
    (hp : ∀ p ∈ ps, p < c) (hr : ∀ q ∈ rs, q < M) :
    ∀ b ∈ (ps.map (· * M)).reverse, ∀ q ∈ rs, b+q < c*M := by
  intro b hb q hq
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hb)
  exact place_lt (hp p hp') (hr q hq)

private theorem selected_build_le (W : ℕ) {M c : ℕ} {ps rs : List ℕ}
    (hp : ∀ p ∈ ps, p < c) (hr : ∀ q ∈ rs, q < M) :
    buildTicks W (ps.map (· * M)).reverse rs ≤ buildCost ps.length rs.length (c*M) W := by
  have hb : ∀ b ∈ (ps.map (· * M)).reverse, b ≤ c*M := by
    intro b hb
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hb)
    exact Nat.mul_le_mul_right M (hp p hp').le
  simpa only [List.length_reverse,List.length_map] using buildTicks_le W hb (selected_places hp hr)

/-- An empty column list costs a single test. Otherwise copy the
selected square, write its size, then check its determinant. -/
def rawTicks (M W : ℕ) (P : ℕ → ℕ → ℤ) (qs ps : List ℕ) :=
  if ps = [] then 1 else
    buildTicks W (ps.map (· * M)).reverse qs.reverse + (2*ps.length+2) +
      checkTicks ps.length W (Det.detTicks ps.length W)
        (Matrix.of fun i j : Fin ps.length => sub P qs ps i j).det + 1

theorem rawTicks_le (W : ℕ) {M c : ℕ} {P : ℕ → ℕ → ℤ} {ps qs : List ℕ}
    (hl : qs.length = ps.length) (hp : ∀ p ∈ ps, p < c) (hq : ∀ q ∈ qs, q < M) :
    rawTicks M W P qs ps ≤ rawCost ps.length M c W := by
  unfold rawTicks rawCost
  split
  · omega
  next h =>
    have hb := selected_build_le W (M := M) (rs := qs.reverse) hp
      (fun q hq' => hq q (List.mem_reverse.mp hq'))
    rw [List.length_reverse,hl] at hb
    have hc := checkTicks_le (Det.detTicks_le W (List.length_pos_iff.mpr h))
      (Matrix.of fun i j : Fin ps.length => sub P qs ps i j).det
    omega

theorem rawTest_exact (hr : Function.Injective r) {M c W : ℕ} {P : ℕ → ℕ → ℤ} {s : Store K}
    (hs : Frame r M c W (pTable M c W P) s) {ps qs : List ℕ} (hl : qs.length = ps.length)
    (hp : ∀ p ∈ ps, p < c) (hq : ∀ q ∈ qs, q < M)
    (hC : s (r .Cols) = ulist (ps.map (· * M)).reverse) (hR : s (r .Rows) = ulist qs.reverse)
    (hN : s (r .Nr) = unary qs.length) (hC' : s (r .Cols') = []) (hR' : s (r .Rows') = [])
    (ht : s (r (.det .tab)) = []) (hz : s (r (.det .size)) = []) :
    Runs (rawTest r) s (s[r .Bad ↦ unary (rawBad W P qs ps) ++ s (r .Bad)])
      (rawTicks M W P qs ps) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  by_cases h0 : ps = []
  · subst h0
    have e : execute (emptyCode (r .Cols)) s = (some true,s) := by
      simp [emptyCode,execute,hC]
    refine (Runs.yes e Runs.nop).congr ?_ (by simp [rawTicks])
    simp [rawBad]
  · have hn : 0 < ps.length := List.length_pos_iff.mpr h0
    have e : execute (emptyCode (r .Cols)) s = (some false,s) := by
      refine emptyCode_ne ?_
      rw [hC]
      exact ulist_ne_nil (by simpa using h0)
    have hbq : ∀ b ∈ (ps.map (· * M)).reverse, ∀ q ∈ qs.reverse, b+q < (pTable M c W P).length := by
      rw [length_pTable]
      exact selected_places hp (fun q hq' => hq q (List.mem_reverse.mp hq'))
    have c1 := build_exact hr hs (pTable_width M c W P) hbq hC hC' hR hR'
    rw [ht,List.append_nil,raw_table hl hp hq] at c1
    have h1 := hs.update hr (x := .det .tab) (by decide) (Det.records ps.length W (sub P qs ps)).flatten
    have c2 := copyAll_runs (X := r .Nr) (Y := r (.det .size)) (T := r .T) (ne (by decide))
      (ne (by decide)) (ne (by decide))
      (s := s[r (.det .tab) ↦ (Det.records ps.length W (sub P qs ps)).flatten])
      (by simp [hr',hs.empty .T (by decide)])
    have e2 : ((s[r (.det .tab) ↦ (Det.records ps.length W (sub P qs ps)).flatten]) (r .Nr)).reverse ++
        (s[r (.det .tab) ↦ (Det.records ps.length W (sub P qs ps)).flatten]) (r (.det .size)) =
        unary ps.length := by
      simp [hr',hN,hz,hl]
    have l2 : ((s[r (.det .tab) ↦ (Det.records ps.length W (sub P qs ps)).flatten]) (r .Nr)).length =
        ps.length := by
      simp [hr',hN,hl]
    rw [e2,l2] at c2
    have c3 := (check_formula hr (h1.update hr (x := .det .size) (by decide) (unary ps.length)) hn
      (A := sub P qs ps) (by simp) (by simp [hr'])).2
    refine (Runs.no e (c1.seq (c2.seq c3))).congr ?_ ?_
    · funext k
      simp only [rawBad,h0,↓reduceIte]
      chain_at k [r (.det .tab),r (.det .size),r .Bad]
    · simp only [rawTicks,h0,↓reduceIte,Nat.add_assoc]

theorem rawTest_runs (hr : Function.Injective r) {M c W : ℕ} {P : ℕ → ℕ → ℤ} {s : Store K}
    (hs : Frame r M c W (pTable M c W P) s) {ps qs : List ℕ} (hl : qs.length = ps.length)
    (hp : ∀ p ∈ ps, p < c) (hq : ∀ q ∈ qs, q < M)
    (hC : s (r .Cols) = ulist (ps.map (· * M)).reverse) (hR : s (r .Rows) = ulist qs.reverse)
    (hN : s (r .Nr) = unary qs.length) (hC' : s (r .Cols') = []) (hR' : s (r .Rows') = [])
    (ht : s (r (.det .tab)) = []) (hz : s (r (.det .size)) = []) :
    RunsLE (rawTest r) s (s[r .Bad ↦ unary (rawBad W P qs ps) ++ s (r .Bad)])
      (rawCost ps.length M c W) :=
  (rawTest_exact hr hs hl hp hq hC hR hN hC' hR' ht hz).le (rawTicks_le W (P := P) hl hp hq)

/-- A bound on an augmented test with `n` selected columns. -/
def augCost (n M c W : ℕ) : ℕ :=
  1 + (2*M+3) + (3*(W+1)+4 + (n*(3*(W+1)+5) + 1 + (n+1))) + buildCost n (n+1) (c*M) W +
    (2*n+2) + 1 + checkCost (n+1) W + (M+1) + (2*M+3)

private theorem extra_row_lt {M k : ℕ} {qs : List ℕ}
    (hq : ∀ q ∈ qs, q < M) (hk : k < M) : ∀ q ∈ k :: qs.reverse, q < M := by
  intro q hq'
  rcases List.mem_cons.mp hq' with rfl | hq'
  · exact hk
  · exact hq q (List.mem_reverse.mp hq')

/-- Push the free row and the column of ones before building the
selected entries. Both become last in the determinant's table. -/
def augTicks (M W : ℕ) (P : ℕ → ℕ → ℤ) (qs ps : List ℕ) (k : ℕ) :=
  let n := ps.length
  1 + (2*k+3) + (3*(W+1)+4 + (n*(3*(W+1)+5) + 1 + (n+1))) +
    buildTicks W (ps.map (· * M)).reverse (k :: qs.reverse) + (2*n+2) + 1 +
    checkTicks (n+1) W (Det.detTicks (n+1) W)
      (Matrix.of fun i j : Fin (n+1) => augSub P qs ps k i j).det + (k+1) + (2*k+3)

theorem augTicks_le (W : ℕ) {M c : ℕ} {P : ℕ → ℕ → ℤ} {ps qs : List ℕ} {k : ℕ}
    (hl : qs.length = ps.length) (hp : ∀ p ∈ ps, p < c) (hq : ∀ q ∈ qs, q < M) (hk : k < M) :
    augTicks M W P qs ps k ≤ augCost ps.length M c W := by
  have hb := selected_build_le W hp (extra_row_lt hq hk)
  rw [List.length_cons,List.length_reverse,hl] at hb
  have hc := checkTicks_le (Det.detTicks_le W (show 0 < ps.length + 1 from Nat.succ_pos _))
    (Matrix.of fun i j : Fin (ps.length+1) => augSub P qs ps k i j).det
  simp only [augTicks,augCost]
  omega

theorem augTest_exact (hr : Function.Injective r) {M c W : ℕ} {P : ℕ → ℕ → ℤ} {s : Store K}
    (hs : Frame r M c W (pTable M c W P) s) {ps qs : List ℕ} {k : ℕ} {fr : List Bool}
    (hl : qs.length = ps.length) (hp : ∀ p ∈ ps, p < c) (hq : ∀ q ∈ qs, q < M) (hk : k < M)
    (hC : s (r .Cols) = ulist (ps.map (· * M)).reverse) (hR : s (r .Rows) = ulist qs.reverse)
    (hN : s (r .Nr) = unary qs.length) (hF : s (r .Free) = unary k ++ false :: fr)
    (hC' : s (r .Cols') = []) (hR' : s (r .Rows') = []) (ht : s (r (.det .tab)) = [])
    (hz : s (r (.det .size)) = []) :
    Runs (augTest r) s
      (s[r .Free ↦ fr][r .Free' ↦ unary k ++ false :: s (r .Free')]
        [r .Bad ↦ unary (augBad W P qs ps k) ++ s (r .Bad)])
      (augTicks M W P qs ps k) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  have zT := hs.empty .T (by decide)
  have c1 := put_runs (r .Rows) false s
  have c2 : Runs (peekRun (r .Free) (r .Rows) (r .T)) (s[r .Rows ↦ false :: s (r .Rows)])
      (s[r .Rows ↦ ulist (k :: qs.reverse)]) (2*k+3) := by
    refine (peekRun_runs (ne (by decide)) (ne (by decide)) (ne (by decide)) (r := fr)
      (by simp [hr',hF]) (by simp [hr',zT])).congr ?_ rfl
    simp [hR]
  have s2 := hs.update hr (x := .Rows) (by decide) (ulist (k :: qs.reverse))
  have c3 := constCol_runs hr s2 (n := ps.length) (by simp [hr',hN,hl])
  have e3 : (s[r .Rows ↦ ulist (k :: qs.reverse)]) (r (.det .tab)) = [] := by simp [hr',ht]
  rw [e3,List.append_nil] at c3
  have s3 := s2.update hr (x := .det .tab) (by decide)
    (List.replicate (ps.length+1) (enc (W+1) 1)).flatten
  have hbq : ∀ b ∈ (ps.map (· * M)).reverse, ∀ q ∈ k :: qs.reverse,
      b+q < (pTable M c W P).length := by
    rw [length_pTable]
    exact selected_places hp (extra_row_lt hq hk)
  have c4 := build_exact hr s3 (pTable_width M c W P) hbq (by simp [hr',hC]) (by simp [hr',hC'])
    (by simp [hr']) (by simp [hr',hR'])
  simp only [Function.update_self] at c4
  rw [Function.update_idem,← List.flatten_append,aug_table hl hp hq hk] at c4
  have s4 := s2.update hr (x := .det .tab) (by decide)
    (Det.records (ps.length+1) W (augSub P qs ps k)).flatten
  have c5 := copyAll_runs (X := r .Nr) (Y := r (.det .size)) (T := r .T) (ne (by decide))
    (ne (by decide)) (ne (by decide))
    (s := (s[r .Rows ↦ ulist (k :: qs.reverse)])[r (.det .tab) ↦
      (Det.records (ps.length+1) W (augSub P qs ps k)).flatten]) (by simp [hr',zT])
  have e5 : ((s[r .Rows ↦ ulist (k :: qs.reverse)])[r (.det .tab) ↦
      (Det.records (ps.length+1) W (augSub P qs ps k)).flatten] (r .Nr)).reverse ++
      (s[r .Rows ↦ ulist (k :: qs.reverse)])[r (.det .tab) ↦
        (Det.records (ps.length+1) W (augSub P qs ps k)).flatten] (r (.det .size)) =
        unary ps.length := by
    simp [hr',hN,hz,hl]
  have l5 : ((s[r .Rows ↦ ulist (k :: qs.reverse)])[r (.det .tab) ↦
      (Det.records (ps.length+1) W (augSub P qs ps k)).flatten] (r .Nr)).length = ps.length := by
    simp [hr',hN,hl]
  rw [e5,l5] at c5
  have c6 := put_runs (r (.det .size)) true
    ((s[r .Rows ↦ ulist (k :: qs.reverse)])[r (.det .tab) ↦
      (Det.records (ps.length+1) W (augSub P qs ps k)).flatten][r (.det .size) ↦ unary ps.length])
  rw [Function.update_self,Function.update_idem,← unary_succ] at c6
  have c7 := (check_formula hr (s4.update hr (x := .det .size) (by decide) (unary (ps.length+1)))
    (n := ps.length+1) (Nat.succ_pos _) (A := augSub P qs ps k) (by simp) (by simp [hr'])).2
  have c8 := dropRun_runs (A := r .Rows) (a := k) (r := ulist qs.reverse)
    (s := ((((s[r .Rows ↦ ulist (k :: qs.reverse)])[r (.det .tab) ↦
      (Det.records (ps.length+1) W (augSub P qs ps k)).flatten])[r (.det .size) ↦
        unary (ps.length+1)])[r (.det .tab) ↦ []][r (.det .size) ↦ []])[r .Bad ↦
          unary (bad W (Matrix.of fun i j : Fin (ps.length+1) => augSub P qs ps k i j).det) ++
          (((s[r .Rows ↦ ulist (k :: qs.reverse)])[r (.det .tab) ↦
            (Det.records (ps.length+1) W (augSub P qs ps k)).flatten])[r (.det .size) ↦
              unary (ps.length+1)]) (r .Bad)]) (by simp [hr'])
  have c9 := transferRun_runs (A := r .Free) (B := r .Free') (T := r .T) (ne (by decide))
    (ne (by decide)) (ne (by decide)) (a := k) (r := fr)
    (s := (((((s[r .Rows ↦ ulist (k :: qs.reverse)])[r (.det .tab) ↦
      (Det.records (ps.length+1) W (augSub P qs ps k)).flatten])[r (.det .size) ↦
        unary (ps.length+1)])[r (.det .tab) ↦ []][r (.det .size) ↦ []])[r .Bad ↦
          unary (bad W (Matrix.of fun i j : Fin (ps.length+1) => augSub P qs ps k i j).det) ++
          (((s[r .Rows ↦ ulist (k :: qs.reverse)])[r (.det .tab) ↦
            (Det.records (ps.length+1) W (augSub P qs ps k)).flatten])[r (.det .size) ↦
              unary (ps.length+1)]) (r .Bad)])[r .Rows ↦ ulist qs.reverse])
    (by simp [hr',hF]) (by simp [hr',zT])
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq
    (c6.seq (c7.seq (c8.seq c9)))))))).congr ?_ ?_
  · funext x
    simp only [augBad]
    chain_at x [r .Rows,r (.det .tab),r (.det .size),r .Bad,r .Free,r .Free']
  · simp only [augTicks,Nat.add_assoc]

theorem augTest_runs (hr : Function.Injective r) {M c W : ℕ} {P : ℕ → ℕ → ℤ} {s : Store K}
    (hs : Frame r M c W (pTable M c W P) s) {ps qs : List ℕ} {k : ℕ} {fr : List Bool}
    (hl : qs.length = ps.length) (hp : ∀ p ∈ ps, p < c) (hq : ∀ q ∈ qs, q < M) (hk : k < M)
    (hC : s (r .Cols) = ulist (ps.map (· * M)).reverse) (hR : s (r .Rows) = ulist qs.reverse)
    (hN : s (r .Nr) = unary qs.length) (hF : s (r .Free) = unary k ++ false :: fr)
    (hC' : s (r .Cols') = []) (hR' : s (r .Rows') = []) (ht : s (r (.det .tab)) = [])
    (hz : s (r (.det .size)) = []) :
    RunsLE (augTest r) s
      (s[r .Free ↦ fr][r .Free' ↦ unary k ++ false :: s (r .Free')]
        [r .Bad ↦ unary (augBad W P qs ps k) ++ s (r .Bad)])
      (augCost ps.length M c W) :=
  (augTest_exact hr hs hl hp hq hk hC hR hN hF hC' hR' ht hz).le
    (augTicks_le W (P := P) hl hp hq hk)

/-- The stores of the augmented tests after `j` free rows. -/
def augStage (r : Reg → K) (s : Store K) (g : ℕ → ℕ) (fs : List ℕ) (j : ℕ) : Store K :=
  s[r .Free ↦ ulist (fs.drop j)][r .Free' ↦ ulist (fs.take j).reverse]
    [r .Bad ↦ unary ((fs.take j).map g).sum ++ s (r .Bad)]

/-- A bound on the augmented tests over `f` free rows. -/
def augsCost (f n M c W : ℕ) : ℕ := f*(augCost n M c W + 1) + 1 + (f*(2*M+4)+1)

def augsTicks (M W : ℕ) (P : ℕ → ℕ → ℤ) (qs ps fs : List ℕ) :=
  scanTicks (augTicks M W P qs ps) fs

theorem augsTicks_le (W : ℕ) {M c : ℕ} {P : ℕ → ℕ → ℤ} {ps qs fs : List ℕ}
    (hl : qs.length = ps.length) (hp : ∀ p ∈ ps, p < c) (hq : ∀ q ∈ qs, q < M)
    (hf : ∀ k ∈ fs, k < M) :
    augsTicks M W P qs ps fs ≤ augsCost fs.length ps.length M c W :=
  scanTicks_le (f := augTicks M W P qs ps) (xs := fs) (L := M) (b := augCost ps.length M c W)
    (fun k hk => (hf k hk).le) (fun k hk => augTicks_le W (P := P) hl hp hq (hf k hk))

theorem augTests_exact (hr : Function.Injective r) {M c W : ℕ} {P : ℕ → ℕ → ℤ} {s : Store K}
    (hs : Frame r M c W (pTable M c W P) s) {ps qs fs : List ℕ} (hl : qs.length = ps.length)
    (hp : ∀ p ∈ ps, p < c) (hq : ∀ q ∈ qs, q < M) (hf : ∀ k ∈ fs, k < M)
    (hC : s (r .Cols) = ulist (ps.map (· * M)).reverse) (hR : s (r .Rows) = ulist qs.reverse)
    (hN : s (r .Nr) = unary qs.length) (hF : s (r .Free) = ulist fs) (hF' : s (r .Free') = [])
    (hC' : s (r .Cols') = []) (hR' : s (r .Rows') = []) (ht : s (r (.det .tab)) = [])
    (hz : s (r (.det .size)) = []) :
    Runs (augTests r) s
      (s[r .Bad ↦ unary (fs.map (augBad W P qs ps)).sum ++ s (r .Bad)])
      (augsTicks M W P qs ps fs) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  have hS : ∀ j, Frame r M c W (pTable M c W P) (augStage r s (augBad W P qs ps) fs j) :=
    fun j => ((hs.update hr (by decide) _).update hr (by decide) _).update hr (by decide) _
  have hFj : ∀ j (hj : j < fs.length), augStage r s (augBad W P qs ps) fs j (r .Free) =
      ulist (fs[j] :: fs.drop (j+1)) := fun j hj => by
    rw [← List.drop_eq_getElem_cons]
    simp [augStage,hr']
  have h0 : augStage r s (augBad W P qs ps) fs 0 = s := by
    funext k
    simp only [augStage,List.drop_zero,List.take_zero,List.reverse_nil,List.map_nil,
      List.sum_nil,unary_zero,List.nil_append]
    chain_at k [r .Free,r .Free',r .Bad]
  have loop := Runs.loop_of (c := peekCode (r .Free)) (p := augTest r) fs.length
    (augStage r s (augBad W P qs ps) fs) (augStage r s (augBad W P qs ps) fs)
    (fun j => augTicks M W P qs ps (fs.getD j 0))
    (fun j hj => Det.peekCode_cons (hFj j hj))
    (fun j hj => by
      have f := augTest_exact hr (hS j) (k := fs[j]) (fr := ulist (fs.drop (j+1))) hl hp hq
        (hf _ (List.getElem_mem hj)) (by simp [augStage,hr',hC]) (by simp [augStage,hr',hR])
        (by simp [augStage,hr',hN]) (by rw [hFj j hj]; rfl) (by simp [augStage,hr',hC'])
        (by simp [augStage,hr',hR']) (by simp [augStage,hr',ht]) (by simp [augStage,hr',hz])
      refine f.congr ?_ (by rw [List.getD_eq_getElem _ _ hj])
      have e1 := take_succ_reverse hj
      have e2 : unary ((fs.take (j+1)).map (augBad W P qs ps)).sum =
          unary (augBad W P qs ps fs[j]) ++ unary ((fs.take j).map (augBad W P qs ps)).sum := by
        rw [List.take_succ_eq_append_getElem hj,List.map_append,List.sum_append,← unary_add]
        congr 1
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        omega
      funext k
      simp only [augStage,e1,e2,List.append_assoc]
      chain_at k [r .Free,r .Free',r .Bad])
    (Det.peekCode_nil (by simp [augStage,hr']))
  rw [h0] at loop
  have c2 := transferAll_runs (A := r .Free') (B := r .Free) (T := r .T) (ne (by decide))
    (ne (by decide)) (ne (by decide)) fs.reverse (s := augStage r s (augBad W P qs ps) fs fs.length)
    (by simp [augStage,hr']) (by simp [augStage,hr',hs.empty .T (by decide)])
  refine (loop.seq c2).congr ?_ rfl
  funext k
  simp only [augStage,List.take_length,List.drop_length,List.reverse_reverse]
  chain_at k [r .Free,r .Free',r .Bad]

theorem augTests_runs (hr : Function.Injective r) {M c W : ℕ} {P : ℕ → ℕ → ℤ} {s : Store K}
    (hs : Frame r M c W (pTable M c W P) s) {ps qs fs : List ℕ} (hl : qs.length = ps.length)
    (hp : ∀ p ∈ ps, p < c) (hq : ∀ q ∈ qs, q < M) (hf : ∀ k ∈ fs, k < M)
    (hC : s (r .Cols) = ulist (ps.map (· * M)).reverse) (hR : s (r .Rows) = ulist qs.reverse)
    (hN : s (r .Nr) = unary qs.length) (hF : s (r .Free) = ulist fs) (hF' : s (r .Free') = [])
    (hC' : s (r .Cols') = []) (hR' : s (r .Rows') = []) (ht : s (r (.det .tab)) = [])
    (hz : s (r (.det .size)) = []) :
    RunsLE (augTests r) s
      (s[r .Bad ↦ unary (fs.map (augBad W P qs ps)).sum ++ s (r .Bad)])
      (augsCost fs.length ps.length M c W) :=
  (augTests_exact hr hs hl hp hq hf hC hR hN hF hF' hC' hR' ht hz).le
    (augsTicks_le W (P := P) hl hp hq hf)

end HasseCounting.Stack.Minor
