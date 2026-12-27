import HasseGridTables

/-! The tables of the grid filter laid down on stacks. A builder runs an entry flow
once for every column and slot, from the last record to the first, so that the records
arrive on the output in the order of `Minor.pTable`. Entry flows compute the zero-one
and power tables of a core order from its length, and the grid filter runs on them:
for a core order `c`, the filter's bits are the grid of `Exec.fixed c`. -/
namespace HasseCounting.Stack.Layout
open Odometer Arith Routines Records

variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-! ### Tables of records -/

/-- The records of column `p`, slot by slot. -/
def column (M : ℕ) (rec : ℕ → ℕ → List Bool) (p : ℕ) : List Bool :=
  ((List.range M).map fun q => rec q p).flatten

/-- The records of the last `j` columns below `c`. -/
def lastColumns (M c : ℕ) (rec : ℕ → ℕ → List Bool) (j : ℕ) : List Bool :=
  ((List.range j).map fun i => column M rec (c-j+i)).flatten

/-- The records of the last `i` slots below `M` of column `p`. -/
def lastSlots (M : ℕ) (rec : ℕ → ℕ → List Bool) (p i : ℕ) : List Bool :=
  ((List.range i).map fun l => rec (M-i+l) p).flatten

theorem lastSlots_succ (M : ℕ) (rec : ℕ → ℕ → List Bool) (p : ℕ) {i : ℕ} (hi : i < M) :
    lastSlots M rec p (i+1) = rec (M-i-1) p ++ lastSlots M rec p i := by
  unfold lastSlots
  rw [List.range_succ_eq_map,List.map_cons,List.flatten_cons,List.map_map]
  have e0 : M - (i+1) + 0 = M - i - 1 := by omega
  have e1 : ∀ l, M - (i+1) + (l+1) = M - i + l := fun l => by omega
  simp only [Function.comp_def,Nat.succ_eq_add_one,e0,e1]

theorem lastColumns_succ (M c : ℕ) (rec : ℕ → ℕ → List Bool) {j : ℕ} (hj : j < c) :
    lastColumns M c rec (j+1) = column M rec (c-j-1) ++ lastColumns M c rec j := by
  unfold lastColumns
  rw [List.range_succ_eq_map,List.map_cons,List.flatten_cons,List.map_map]
  have e0 : c - (j+1) + 0 = c - j - 1 := by omega
  have e1 : ∀ i, c - (j+1) + (i+1) = c - j + i := fun i => by omega
  simp only [Function.comp_def,Nat.succ_eq_add_one,e0,e1]

/-- The records of `c` columns of `M` slots, column by column. -/
def table (M c : ℕ) (rec : ℕ → ℕ → List Bool) : List Bool :=
  ((List.range (c*M)).map fun a => rec (a % M) (a / M)).flatten

theorem table_eq (M c : ℕ) (rec : ℕ → ℕ → List Bool) :
    table M c rec = ((List.range c).map (column M rec)).flatten := by
  induction c with
  | zero => simp [table]
  | succ c ih =>
    rw [List.range_succ,List.map_append,List.flatten_append,← ih]
    simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
    unfold table column
    rw [Nat.succ_mul,List.range_add,List.map_append,List.flatten_append,List.map_map]
    congr 2
    refine List.map_congr_left fun q hq => ?_
    rw [List.mem_range] at hq
    simp only [Function.comp]
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hq,
      Nat.add_mul_div_right _ _ (by omega : 0 < M),Nat.div_eq_of_lt hq,Nat.zero_add]

theorem table_pTable (M c W : ℕ) (P : ℕ → ℕ → ℤ) :
    table M c (fun q p => enc (W+1) (P q p)) = (Minor.pTable M c W P).flatten := rfl

private theorem changeEnds {p : Flow K} {s s' t t' : Store K} {n : ℕ}
    (run : Runs p s t n) (hs : s = s') (ht : t = t') : Runs p s' t' n :=
  hs ▸ ht ▸ run

/-! ### The builder -/

/-- Run `entry` for every column below the unary `c` on `Pc` and every slot below the
unary `M` on `Qc`, from the last column and slot to the first. Inside the entry the
column and the slot are in unary on `Pc` and `Qc`. -/
def build (Pc Pc' Qc Qc' : K) (entry : Flow K) : Flow K := times Pc Pc' (times Qc Qc' entry)

/-- A bound on the builder for `c` columns of `M` slots and entries of cost `e`. -/
def buildCost (M c e : ℕ) : ℕ := c*((M*(e+1)+M+2)+1)+c+2

private def columnTicks (M : ℕ) (f : ℕ → ℕ → ℕ) (j : ℕ) :=
  (∑ i ∈ Finset.range M, (f j i + 1)) + M + 2

private def visitTicks (M c : ℕ) (f : ℕ → ℕ → ℕ) :=
  (∑ j ∈ Finset.range c, (columnTicks M f j + 1)) + c + 2

/-- Charge each entry at the slot and column remaining on the counters.
Both loops restore their counters, even when a dimension is zero. -/
def buildTicks (M c : ℕ) (e : ℕ → ℕ → ℕ) :=
  visitTicks M c (fun j i => e (M-i-1) (c-j-1))

private theorem visitTicks_le {M c b : ℕ} {f : ℕ → ℕ → ℕ}
    (le : ∀ j < c, ∀ i < M, f j i ≤ b) : visitTicks M c f ≤ buildCost M c b := by
  have cols (j : ℕ) (hj : j < c) : columnTicks M f j ≤ M*(b+1)+M+2 := by
    have h : (∑ i ∈ Finset.range M, (f j i + 1)) ≤ ∑ _i ∈ Finset.range M, (b+1) :=
      Finset.sum_le_sum fun i hi => Nat.add_le_add_right (le j hj i (Finset.mem_range.mp hi)) 1
    rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at h
    exact Nat.add_le_add_right (Nat.add_le_add_right h M) 2
  have h : (∑ j ∈ Finset.range c, (columnTicks M f j + 1)) ≤
      ∑ _j ∈ Finset.range c, (M*(b+1)+M+2+1) :=
    Finset.sum_le_sum fun j hj => Nat.add_le_add_right (cols j (Finset.mem_range.mp hj)) 1
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at h
  exact Nat.add_le_add_right (Nat.add_le_add_right h c) 2

theorem buildTicks_le {M c b : ℕ} {e : ℕ → ℕ → ℕ}
    (le : ∀ p < c, ∀ q < M, e q p ≤ b) : buildTicks M c e ≤ buildCost M c b :=
  visitTicks_le (M := M) (c := c) (f := fun j i => e (M-i-1) (c-j-1))
    fun j hj i hi => le (c-j-1) (by omega) (M-i-1) (by omega)

/-- Only the visits with their actual output suffixes are needed.
This also allows a uniform bound when elapsed time depends on the suffix. -/
private theorem build_visits {Pc Pc' Qc Qc' Out : K} (h : [Pc,Pc',Qc,Qc',Out].Nodup)
    {entry : Flow K} {M c : ℕ} (rec : ℕ → ℕ → List Bool) (f : ℕ → ℕ → ℕ) {s : Store K}
    (hP : s Pc = unary c) (hP' : s Pc' = []) (hQ : s Qc = unary M) (hQ' : s Qc' = [])
    (hent : ∀ j < c, ∀ i < M,
      let p := c-j-1
      let q := M-i-1
      let o := lastSlots M rec p i ++ lastColumns M c rec j ++ s Out
      let v := s[Pc ↦ unary p][Pc' ↦ unary (j+1)][Qc ↦ unary q][Qc' ↦ unary (i+1)]
      Runs entry (v[Out ↦ o]) (v[Out ↦ rec q p ++ o]) (f j i)) :
    Runs (build Pc Pc' Qc Qc' entry) s (s[Out ↦ table M c rec ++ s Out])
      (visitTicks M c f) := by
  have h' := h
  nodup_ne h'
  let S : ℕ → Store K := fun j =>
    s[Pc ↦ unary (c-j)][Pc' ↦ unary j][Out ↦ lastColumns M c rec j ++ s Out]
  have outer := Grid.times_loop_exact (I := Pc) (I' := Pc') (p := times Qc Qc' entry) (by assumption)
    c S (columnTicks M f) (fun j _ => by simp [S, *])
    (fun j _ => by simp [S, *]) ?_
  · have l0 : lastColumns M c rec 0 = [] := rfl
    have lc : lastColumns M c rec c = table M c rec := by
      rw [table_eq]
      simp [lastColumns]
    refine changeEnds outer ?_ ?_
    · funext k
      simp only [S]
      chain_at k [Pc,Pc',Out]
    · funext k
      simp only [S]
      chain_at k [Pc,Pc',Out]
  · intro j hj
    have l0 : lastSlots M rec (c-j-1) 0 = [] := rfl
    have lm : lastSlots M rec (c-j-1) M = column M rec (c-j-1) := by
      simp [lastSlots,column]
    have ls := lastColumns_succ M c rec hj
    have e1 : c - (j+1) = c - j - 1 := by omega
    let T : ℕ → Store K := fun i =>
      s[Pc ↦ unary (c-j-1)][Pc' ↦ unary (j+1)][Qc ↦ unary (M-i)][Qc' ↦ unary i]
        [Out ↦ lastSlots M rec (c-j-1) i ++ lastColumns M c rec j ++ s Out]
    have inner := Grid.times_loop_exact (I := Qc) (I' := Qc') (p := entry) (by assumption) M T (f j)
      (fun i _ => by simp [T, *])
      (fun i _ => by simp [T, *]) ?_
    · refine changeEnds inner ?_ ?_
      · funext k
        simp only [S,T]
        chain_at k [Pc,Pc',Qc,Qc',Out]
      · funext k
        simp only [S,T,List.append_assoc]
        chain_at k [Pc,Pc',Qc,Qc',Out]
    · intro i hi
      have ls' := lastSlots_succ M rec (c-j-1) hi
      have e2 : M - (i+1) = M - i - 1 := by omega
      refine changeEnds (hent j hj i hi) ?_ ?_
      · funext k
        simp only [T]
        chain_at k [Pc,Pc',Qc,Qc',Out]
      · funext k
        simp only [T]
        chain_at k [Pc,Pc',Qc,Qc',Out]

theorem build_exact {Pc Pc' Qc Qc' Out : K} (h : [Pc,Pc',Qc,Qc',Out].Nodup) {entry : Flow K}
    {M c : ℕ} {e : ℕ → ℕ → ℕ} (rec : ℕ → ℕ → List Bool) {s : Store K}
    (hP : s Pc = unary c) (hP' : s Pc' = []) (hQ : s Qc = unary M) (hQ' : s Qc' = [])
    (hent : ∀ p < c, ∀ q < M, ∀ a b o : List Bool,
      Runs entry (s[Pc ↦ unary p][Pc' ↦ a][Qc ↦ unary q][Qc' ↦ b][Out ↦ o])
        (s[Pc ↦ unary p][Pc' ↦ a][Qc ↦ unary q][Qc' ↦ b][Out ↦ rec q p ++ o]) (e q p)) :
    Runs (build Pc Pc' Qc Qc' entry) s (s[Out ↦ table M c rec ++ s Out])
      (buildTicks M c e) := by
  refine build_visits h rec (fun j i => e (M-i-1) (c-j-1)) hP hP' hQ hQ' ?_
  intro j hj i hi
  exact hent (c-j-1) (by omega) (M-i-1) (by omega) (unary (j+1)) (unary (i+1))
    (lastSlots M rec (c-j-1) i ++ lastColumns M c rec j ++ s Out)

theorem build_runs {Pc Pc' Qc Qc' Out : K} (h : [Pc,Pc',Qc,Qc',Out].Nodup) {entry : Flow K}
    {M c e : ℕ} (rec : ℕ → ℕ → List Bool) {s : Store K}
    (hP : s Pc = unary c) (hP' : s Pc' = []) (hQ : s Qc = unary M) (hQ' : s Qc' = [])
    (hent : ∀ p < c, ∀ q < M, ∀ a b o : List Bool,
      RunsLE entry (s[Pc ↦ unary p][Pc' ↦ a][Qc ↦ unary q][Qc' ↦ b][Out ↦ o])
        (s[Pc ↦ unary p][Pc' ↦ a][Qc ↦ unary q][Qc' ↦ b][Out ↦ rec q p ++ o]) e) :
    RunsLE (build Pc Pc' Qc Qc' entry) s (s[Out ↦ table M c rec ++ s Out])
      (buildCost M c e) := by
  have visits := fun (j : ℕ) (hj : j < c) (i : ℕ) (hi : i < M) =>
    hent (c-j-1) (by omega) (M-i-1) (by omega) (unary (j+1)) (unary (i+1))
      (lastSlots M rec (c-j-1) i ++ lastColumns M c rec j ++ s Out)
  choose ticks le run using visits
  let f (j i : ℕ) := if h : j < c ∧ i < M then ticks j h.1 i h.2 else 0
  have tr := build_visits h (entry := entry) rec f hP hP' hQ hQ' (fun j hj i hi => by
    simpa only [f,dif_pos (And.intro hj hi)] using run j hj i hi)
  exact tr.le (visitTicks_le fun j hj i hi => by
    simpa only [f,dif_pos (And.intro hj hi)] using le j hj i hi)

/-! ### The power table -/

theorem clear_update {u : Wiring K} {s : Store K} (hu : u.Clear s) {A : K}
    (hA : A ∉ u.list) (x : List Bool) : u.Clear (s[A ↦ x]) := by
  intro B hB
  have hBA : B ≠ A := by
    rintro rfl
    exact hA hB
  rw [Function.update_of_ne hBA]
  exact hu B hB

/-- Push on `Out` the word of `(q+1)^(p+1)` at the unary width on `Wd`, for the slot `q`
on `Qc` and the column `p` on `Pc`. -/
def powEntry (u : Wiring K) (Pc Qc Out Wd Wd' N N' One X Acc T T' : K) : Flow K :=
  .seq (copyAll Qc N T) (.seq (put N true) (.seq (natWordFlow u Wd Wd' N N' One X T T')
    (.seq (dropAll N) (.seq (oneWord Wd Wd' Acc) (.seq (copyAll Pc N T) (.seq (put N true)
      (.seq (times N N' (mulByFlow u X Acc T T')) (.seq (dropAll N) (.seq (dropAll X)
        (moveWord Acc Out T))))))))))

/-- A counted loop whose body has the same duration on every visit. -/
private theorem times_fixed {I I' : K} (hII : I ≠ I') {p : Flow K} (i : ℕ)
    (S : ℕ → Store K) (b : ℕ)
    (hI : ∀ j ≤ i, S j I = unary (i-j)) (hI' : ∀ j ≤ i, S j I' = unary j)
    (body : ∀ j < i, Runs p ((S j)[I ↦ unary (i-j-1)][I' ↦ unary (j+1)]) (S (j+1)) b) :
    Runs (times I I' p) (S 0) ((S i)[I ↦ unary i][I' ↦ []]) (i*(b+1)+i+2) := by
  have run := Grid.times_loop_exact hII i S (fun _ => b) hI hI' body
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at run
  exact run

/-- Exact duration of the power entry at width `W+1` for the slot `q` and the column `p`. -/
def powCost (W q p : ℕ) : ℕ :=
  (2*q+2) + 1 + ((q+1)*(9*(W+1)+10) + (q+1) + 7*W + 16) + (q+2) + (3*W+7) + (2*p+2) + 1 +
    ((p+1)*((7*(W+1)+7+mulCost (W+1))+1)+(p+1)+2) + (p+2) + (W+2) + (2*(W+1)+2)

theorem powEntry_exact (u : Wiring K) {Pc Qc Out Wd Wd' N N' One X Acc T T' : K}
    (h : (Pc :: Qc :: Out :: Wd :: Wd' :: N :: N' :: One :: X :: Acc :: T :: T' :: u.list).Nodup)
    (W q p : ℕ) {s : Store K} (hP : s Pc = unary p) (hQ : s Qc = unary q)
    (hW : s Wd = unary (W+1)) (hW' : s Wd' = []) (hN : s N = []) (hN' : s N' = [])
    (hOne : s One = []) (hX : s X = []) (hA : s Acc = []) (hT : s T = []) (hT' : s T' = [])
    (hu : u.Clear s) :
    Runs (powEntry u Pc Qc Out Wd Wd' N N' One X Acc T T') s
      (s[Out ↦ enc (W+1) (Grid.powerZ q p) ++ s Out]) (powCost W q p) := by
  have h' := h
  simp only [Wiring.list] at h'
  nodup_ne h'
  have nN : N ∉ u.list := by simp [Wiring.list, *]
  have nN' : N' ∉ u.list := by simp [Wiring.list, *]
  have nX : X ∉ u.list := by simp [Wiring.list, *]
  have nA : Acc ∉ u.list := by simp [Wiring.list, *]
  set x : ℤ := ((q+1 : ℕ) : ℤ) with hx
  set e : List Bool := enc (W+1) (x^(p+1)) with he
  have r1 : Runs (copyAll Qc N T) s (s[N ↦ unary q]) (2*q+2) :=
    (copyAll_runs (X := Qc) (Y := N) (T := T) (by assumption) (by assumption) (by assumption)
      (s := s) hT).congr (by simp [hQ,hN]) (by simp [hQ])
  have r2 : Runs (put N true) (s[N ↦ unary q]) (s[N ↦ unary (q+1)]) 1 :=
    (put_runs N true _).congr (by simp [unary_succ]) rfl
  have r3 : Runs (natWordFlow u Wd Wd' N N' One X T T') (s[N ↦ unary (q+1)])
      (s[N ↦ unary (q+1)][X ↦ enc (W+1) x]) ((q+1)*(9*(W+1)+10) + (q+1) + 7*W + 16) :=
    natWordFlow_runs u (by simp only [Wiring.list]; nodup_intro) W (q+1) (by simp [*])
      (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*])
      (clear_update hu nN _) (by simp [*]) (by simp [*])
  have r4 : Runs (dropAll N) (s[N ↦ unary (q+1)][X ↦ enc (W+1) x]) (s[X ↦ enc (W+1) x])
      (q+2) := by
    refine (dropAll_eq (A := N) (unary (q+1)) (by simp [*])).congr ?_
      (by simp)
    funext k
    chain_at k [N,X]
  have r5 : Runs (oneWord Wd Wd' Acc) (s[X ↦ enc (W+1) x])
      (s[X ↦ enc (W+1) x][Acc ↦ enc (W+1) 1]) (3*W+7) :=
    oneWord_runs (by nodup_intro) W (by simp [*]) (by simp [*]) (by simp [*])
  set s4 := s[X ↦ enc (W+1) x][Acc ↦ enc (W+1) 1] with hs4
  have r6 : Runs (copyAll Pc N T) s4 (s4[N ↦ unary p]) (2*p+2) :=
    (copyAll_runs (X := Pc) (Y := N) (T := T) (by assumption) (by assumption) (by assumption)
      (s := s4) (by simp [s4, *])).congr (by simp [s4, *]) (by simp [s4, *])
  have r7 : Runs (put N true) (s4[N ↦ unary p]) (s4[N ↦ unary (p+1)]) 1 :=
    (put_runs N true _).congr (by simp [unary_succ]) rfl
  have hu4 : u.Clear s4 := clear_update (clear_update hu nX _) nA _
  let S : ℕ → Store K := fun i => s4[N ↦ unary (p+1-i)][N' ↦ unary i][Acc ↦ enc (W+1) (x^i)]
  have r8 : Runs (times N N' (mulByFlow u X Acc T T')) (s4[N ↦ unary (p+1)])
      (s4[N ↦ unary (p+1)][Acc ↦ e]) ((p+1)*((7*(W+1)+7+mulCost (W+1))+1)+(p+1)+2) := by
    have loop := times_fixed (I := N) (I' := N') (p := mulByFlow u X Acc T T')
      (by assumption) (p+1) S (7*(W+1)+7+mulCost (W+1)) (fun i _ => by simp [S, *])
      (fun i _ => by simp [S, *]) ?_
    · refine changeEnds loop ?_ ?_
      · funext k
        simp only [S,pow_zero,Nat.sub_zero]
        chain_at k [N,N',Acc,X]
      · funext k
        simp only [S,Nat.sub_self]
        chain_at k [N,N',Acc,X]
    · intro i hi
      have hc : u.Clear ((S i)[N ↦ unary (p+1-i-1)][N' ↦ unary (i+1)]) :=
        clear_update (clear_update (clear_update (clear_update (clear_update hu4 nN _) nN' _)
          nA _) nN _) nN' _
      refine (mulByFlow_runs u (by simp only [Wiring.list]; nodup_intro) (W+1) (x^i) x
        (s := (S i)[N ↦ unary (p+1-i-1)][N' ↦ unary (i+1)]) (by simp [S,s4, *])
        (by simp [S, *]) hc (by simp [S,s4, *]) (by simp [S,s4, *])).congr ?_ rfl
      have e1 : p+1-(i+1) = p+1-i-1 := by omega
      funext k
      simp only [S,← pow_succ,e1]
      chain_at k [N,N',Acc]
  have r9 : Runs (dropAll N) (s4[N ↦ unary (p+1)][Acc ↦ e]) (s[X ↦ enc (W+1) x][Acc ↦ e])
      (p+2) := by
    refine (dropAll_eq (A := N) (unary (p+1)) (by simp [*])).congr ?_
      (by simp)
    funext k
    simp only [s4]
    chain_at k [N,X,Acc]
  have r10 : Runs (dropAll X) (s[X ↦ enc (W+1) x][Acc ↦ e]) (s[Acc ↦ e]) (W+2) := by
    refine (dropAll_eq (A := X) (enc (W+1) x) (by simp [*])).congr ?_
      (by simp [enc_length])
    funext k
    chain_at k [X,Acc]
  have r11 : Runs (moveWord Acc Out T) (s[Acc ↦ e]) (s[Out ↦ enc (W+1) (Grid.powerZ q p) ++ s Out])
      (2*(W+1)+2) := by
    have ep : e = enc (W+1) (Grid.powerZ q p) := by
      simp only [he,hx,Grid.powerZ]
      push_cast
      rfl
    refine (moveWord_runs (A := Acc) (B := Out) (T := T) (by nodup_intro) e (by simp)
      (by simp [*])).congr ?_ (by simp [enc_length,he])
    rw [← ep]
    funext k
    chain_at k [Acc,Out]
  refine (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq (r9.seq
    (r10.seq r11)))))))))).congr rfl ?_
  unfold powCost
  ring

theorem powEntry_runs (u : Wiring K) {Pc Qc Out Wd Wd' N N' One X Acc T T' : K}
    (h : (Pc :: Qc :: Out :: Wd :: Wd' :: N :: N' :: One :: X :: Acc :: T :: T' :: u.list).Nodup)
    (W q p : ℕ) {s : Store K} (hP : s Pc = unary p) (hQ : s Qc = unary q)
    (hW : s Wd = unary (W+1)) (hW' : s Wd' = []) (hN : s N = []) (hN' : s N' = [])
    (hOne : s One = []) (hX : s X = []) (hA : s Acc = []) (hT : s T = []) (hT' : s T' = [])
    (hu : u.Clear s) :
    RunsLE (powEntry u Pc Qc Out Wd Wd' N N' One X Acc T T') s
      (s[Out ↦ enc (W+1) (Grid.powerZ q p) ++ s Out]) (powCost W q p) :=
  (powEntry_exact u h W q p hP hQ hW hW' hN hN' hOne hX hA hT hT' hu).le le_rfl

/-! ### Unary division -/

theorem tail_unary (n : ℕ) : (unary n).tail = unary (n-1) := by
  cases n <;> rfl

/-- Divide the unary number on `X` by the unary number on `D`. The quotient is pushed in
unary on `A`, the remainder is left on `X` and `D` is restored. -/
def divLoop (X D A X' D' R : K) : Flow K :=
  .seq (cmpFlow D X D' X' R (· != .gt))
    (.loop (popCode R) (.seq (times D D' (drop X)) (.seq (put A true)
      (cmpFlow D X D' X' R (· != .gt)))))

/-- A bound on the division of `x` by `d`. -/
def divCost (x d : ℕ) : ℕ := (3*d+3) + ((x/d)*((d*(1+1)+d+2) + 1 + (3*d+3) + 1) + 1)

/-- The final comparison consumes only the remainder. The preceding
comparisons each consume the entire divisor. -/
def divLoopTicks (x d : ℕ) :=
  (3*(x%d)+3) + ((x/d)*((d*(1+1)+d+2) + 1 + (3*d+3) + 1) + 1)

theorem divLoopTicks_le {x d : ℕ} (hd : 0 < d) : divLoopTicks x d ≤ divCost x d := by
  unfold divLoopTicks divCost
  have := Nat.mod_lt x hd
  omega

private theorem div_comparisons {x d : ℕ} (hd : 0 < d) (b : ℕ) :
    let c := fun i => 3*min d (x-i*d)+3
    c 0 + ((∑ i ∈ Finset.range (x/d), (b + c (i+1) + 1)) + 1) =
      (3*(x%d)+3) + ((x/d)*(b+(3*d+3)+1)+1) := by
  intro c
  have eq : c 0 + (∑ i ∈ Finset.range (x/d), c (i+1)) =
      (∑ i ∈ Finset.range (x/d), c i) + c (x/d) := by
    rw [← Finset.sum_range_succ,Finset.sum_range_succ',add_comm]
  have prev : (∑ i ∈ Finset.range (x/d), c i) = ∑ _i ∈ Finset.range (x/d), (3*d+3) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have le : (i+1)*d ≤ x := (Nat.le_div_iff_mul_le hd).mp (Finset.mem_range.mp hi)
    rw [Nat.succ_mul] at le
    dsimp only [c]
    rw [min_eq_left (by omega : d ≤ x-i*d)]
  have last : c (x/d) = 3*(x%d)+3 := by
    have e : x - x/d*d = x % d := by
      have := Nat.div_add_mod' x d
      omega
    dsimp only [c]
    rw [e,min_eq_right (Nat.mod_lt x hd).le]
  rw [prev,last,Finset.sum_const,Finset.card_range,smul_eq_mul] at eq
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul]
  rw [Nat.mul_add (x/d) (b+(3*d+3)) 1, Nat.mul_add (x/d) b (3*d+3)]
  omega

theorem divLoop_exact {X D A X' D' R : K} (h : [X,D,A,X',D',R].Nodup) {x d : ℕ} (hd : 0 < d)
    {s : Store K} (hX : s X = unary x) (hD : s D = unary d) (hX' : s X' = [])
    (hD' : s D' = []) :
    Runs (divLoop X D A X' D' R) s (s[X ↦ unary (x % d)][A ↦ unary (x / d) ++ s A])
      (divLoopTicks x d) := by
  have h' := h
  nodup_ne h'
  have hc : CmpRegs D X D' X' R := ⟨by assumption,by assumption,by assumption,by assumption,
    by assumption,by assumption,by assumption,by assumption,by assumption,by assumption⟩
  have u0 : unary 0 = [] := rfl
  let P : ℕ → Store K := fun i =>
    s[X ↦ unary (x - i*d)][A ↦ unary i ++ s A][R ↦ decide (d ≤ x - i*d) :: s R]
  let Q : ℕ → Store K := fun i => s[X ↦ unary (x - i*d)][A ↦ unary i ++ s A][R ↦ s R]
  let cmp := fun i => 3*min d (x-i*d)+3
  have r0 : Runs (cmpFlow D X D' X' R (· != .gt)) s (P 0) (cmp 0) := by
    refine (cmpFlow_runs hc (· != .gt) hD hX hD' hX').congr ?_ (by simp [cmp])
    rw [compare_ne_gt]
    funext k
    simp only [P,Nat.zero_mul,Nat.sub_zero]
    chain_at k [X,A,R]
  have loop := Runs.loop_of (c := popCode R)
    (p := .seq (times D D' (drop X)) (.seq (put A true) (cmpFlow D X D' X' R (· != .gt))))
    (x/d) P Q (fun i => ((d*(1+1)+d+2) + 1) + cmp (i+1)) (T := Q (x/d)) ?_ ?_ ?_
  · refine (r0.seq loop).congr ?_ (div_comparisons (x := x) hd (d*(1+1)+d+2+1))
    have e : x - x/d*d = x % d := by
      have := Nat.div_add_mod' x d
      omega
    funext k
    simp only [Q,e]
    chain_at k [X,A,R]
  · intro i hi
    have hle : (i+1)*d ≤ x := (Nat.le_div_iff_mul_le hd).mp hi
    have e : decide (d ≤ x - i*d) = true := by
      rw [Nat.succ_mul] at hle
      simp only [decide_eq_true_eq]
      omega
    simp [popCode,execute,P,Q,e]
  · intro i _
    have e1 : x - (i+1)*d = x - i*d - d := by
      rw [Nat.succ_mul]
      omega
    let S : ℕ → Store K := fun j => (Q i)[D ↦ unary (d-j)][D' ↦ unary j][X ↦ unary (x - i*d - j)]
    have t := times_fixed (I := D) (I' := D') (p := drop X) (by assumption) d S 1
      (fun j _ => by simp [S, *]) (fun j _ => by simp [S, *]) ?_
    · have t' : Runs (times D D' (drop X)) (Q i) ((Q i)[X ↦ unary (x - i*d - d)])
          (d*(1+1)+d+2) := by
        refine changeEnds t ?_ ?_
        · funext k
          simp only [S,Q,Nat.sub_zero]
          chain_at k [D,D',X,A,R]
        · funext k
          simp only [S,Q,Nat.sub_self]
          chain_at k [D,D',X,A,R]
      have p2 := put_runs A true ((Q i)[X ↦ unary (x - i*d - d)])
      have c3 := cmpFlow_runs hc (· != .gt) (x := d) (y := x - i*d - d)
        (s := ((Q i)[X ↦ unary (x - i*d - d)])[A ↦ true :: ((Q i)[X ↦ unary (x - i*d - d)]) A])
        (by simp [Q, *]) (by simp [Q, *]) (by simp [Q, *]) (by simp [Q, *])
      refine (t'.seq (p2.seq c3)).congr ?_ (by simp only [cmp,e1,Nat.add_assoc])
      rw [compare_ne_gt]
      funext k
      simp only [P,Q,e1,unary_succ]
      chain_at k [X,A,R]
    · intro j _
      have tu := tail_unary
      have e2 : d - (j+1) = d - j - 1 := by omega
      have e3 : x - i*d - (j+1) = x - i*d - j - 1 := by omega
      refine (drop_runs X _).congr ?_ rfl
      funext k
      simp only [S]
      chain_at k [D,D',X]
  · have e : decide (d ≤ x - x/d*d) = false := by
      have := Nat.div_add_mod' x d
      have := Nat.mod_lt x hd
      simp only [decide_eq_false_iff_not,not_le]
      omega
    simp [popCode,execute,P,Q,e]

theorem divLoop_runs {X D A X' D' R : K} (h : [X,D,A,X',D',R].Nodup) {x d : ℕ} (hd : 0 < d)
    {s : Store K} (hX : s X = unary x) (hD : s D = unary d) (hX' : s X' = [])
    (hD' : s D' = []) :
    RunsLE (divLoop X D A X' D' R) s (s[X ↦ unary (x % d)][A ↦ unary (x / d) ++ s A])
      (divCost x d) :=
  (divLoop_exact h hd hX hD hX' hD').le (divLoopTicks_le hd)

/-! ### Entries of the zero-one table -/

theorem emptyCode_unary {A : K} {n : ℕ} {s : Store K} (hA : s A = unary n) :
    execute (emptyCode A) s = (some (decide (n = 0)),s) := by
  cases n with
  | zero =>
    have e : s[A ↦ []] = s := Function.update_eq_self_iff.mpr (by rw [hA]; rfl)
    simp [emptyCode,execute,hA,unary,e]
  | succ n =>
    rw [Minor.emptyCode_ne (by rw [hA,unary_succ]; exact List.cons_ne_nil _ _)]
    simp

theorem compare_eq_gt' (a b : ℕ) : (compare a b == .gt) = decide (b < a) := by
  rcases lt_trichotomy a b with h | h | h
  · simp [Nat.compare_eq_lt.mpr h,Nat.not_lt.mpr h.le]
  · simp [h]
  · simp [Nat.compare_eq_gt.mpr h,h]

theorem compare_ne_eq (a b : ℕ) : (compare a b != .eq) = decide (a ≠ b) := by
  rcases lt_trichotomy a b with h | h | h
  · simp [Nat.compare_eq_lt.mpr h,h.ne]
  · simp [h]
  · simp [Nat.compare_eq_gt.mpr h,h.ne']

/-- Decode the type number `p ≥ h` on `Pc`, for the core length `h` on `H`. The end points
`(p-h)/(h+1)` and `(p-h)%(h+1)` of the outsider type arrive in unary on the empty `A` and `X`. -/
def decodeType (Pc H X D A S1 S2 R T : K) : Flow K :=
  .seq (copyAll Pc X T) (.seq (times H S1 (drop X)) (.seq (copyAll H D T) (.seq (put D true)
    (.seq (divLoop X D A S1 S2 R) (dropAll D)))))

/-- A bound on the type decoding. -/
def decodeCost (p h : ℕ) : ℕ :=
  (2*p+2) + (h*(1+1)+h+2) + (2*h+2) + 1 + divCost (p-h) (h+1) + (h+2)

def decodeTicks (p h : ℕ) :=
  (2*p+2) + (h*(1+1)+h+2) + (2*h+2) + 1 + divLoopTicks (p-h) (h+1) + (h+2)

theorem decodeTicks_le (p h : ℕ) : decodeTicks p h ≤ decodeCost p h := by
  unfold decodeTicks decodeCost
  have := divLoopTicks_le (x := p-h) (d := h+1) (by omega)
  omega

theorem decodeType_exact {Pc H X D A S1 S2 R T : K} (hn : [Pc,H,X,D,A,S1,S2,R,T].Nodup)
    {p h : ℕ} {s : Store K} (hP : s Pc = unary p) (hH : s H = unary h) (hX : s X = [])
    (hD : s D = []) (hA : s A = []) (hS1 : s S1 = []) (hS2 : s S2 = []) (hT : s T = []) :
    Runs (decodeType Pc H X D A S1 S2 R T) s
      (s[X ↦ unary ((p-h) % (h+1))][A ↦ unary ((p-h) / (h+1))]) (decodeTicks p h) := by
  have h' := hn
  nodup_ne h'
  have tu := tail_unary
  have r1 : Runs (copyAll Pc X T) s (s[X ↦ unary p]) (2*p+2) :=
    (copyAll_runs (X := Pc) (Y := X) (T := T) (by assumption) (by assumption) (by assumption)
      hT).congr (by simp [hP,hX]) (by simp [hP])
  let S : ℕ → Store K := fun j => s[X ↦ unary (p-j)][H ↦ unary (h-j)][S1 ↦ unary j]
  have r2 : Runs (times H S1 (drop X)) (s[X ↦ unary p]) (s[X ↦ unary (p-h)])
      (h*(1+1)+h+2) := by
    have t := times_fixed (I := H) (I' := S1) (p := drop X) (by assumption) h S 1
      (fun j _ => by simp [S, *]) (fun j _ => by simp [S, *]) ?_
    · refine changeEnds t ?_ ?_
      · funext k
        simp only [S,Nat.sub_zero]
        chain_at k [X,H,S1]
      · funext k
        simp only [S,Nat.sub_self]
        chain_at k [X,H,S1]
    · intro j _
      have e2 : h - (j+1) = h - j - 1 := by omega
      have e3 : p - (j+1) = p - j - 1 := by omega
      refine (drop_runs X _).congr ?_ rfl
      funext k
      simp only [S]
      chain_at k [X,H,S1]
  have r3 : Runs (copyAll H D T) (s[X ↦ unary (p-h)]) (s[X ↦ unary (p-h)][D ↦ unary h])
      (2*h+2) :=
    (copyAll_runs (X := H) (Y := D) (T := T) (by assumption) (by assumption) (by assumption)
      (by simp [*])).congr (by simp [*]) (by simp [*])
  have r4 : Runs (put D true) (s[X ↦ unary (p-h)][D ↦ unary h])
      (s[X ↦ unary (p-h)][D ↦ unary (h+1)]) 1 :=
    (put_runs D true _).congr (by simp [unary_succ]) rfl
  have r5 := divLoop_exact (X := X) (D := D) (A := A) (X' := S1) (D' := S2) (R := R)
    (by nodup_intro) (x := p-h) (d := h+1) (by omega) (s := s[X ↦ unary (p-h)][D ↦ unary (h+1)])
    (by simp [*]) (by simp) (by simp [*]) (by simp [*])
  have r6 := dropAll_eq (A := D) (unary (h+1))
    (s := s[X ↦ unary (p-h)][D ↦ unary (h+1)][X ↦ unary ((p-h) % (h+1))]
      [A ↦ unary ((p-h) / (h+1)) ++ s[X ↦ unary (p-h)][D ↦ unary (h+1)] A]) (by simp [*])
  refine (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq r6))))).congr ?_
    (by simp only [decodeTicks,length_unary,Nat.add_assoc])
  funext k
  chain_at k [X,D,A]

theorem decodeType_runs {Pc H X D A S1 S2 R T : K} (hn : [Pc,H,X,D,A,S1,S2,R,T].Nodup)
    {p h : ℕ} {s : Store K} (hP : s Pc = unary p) (hH : s H = unary h) (hX : s X = [])
    (hD : s D = []) (hA : s A = []) (hS1 : s S1 = []) (hS2 : s S2 = []) (hT : s T = []) :
    RunsLE (decodeType Pc H X D A S1 S2 R T) s
      (s[X ↦ unary ((p-h) % (h+1))][A ↦ unary ((p-h) / (h+1))]) (decodeCost p h) :=
  (decodeType_exact hn hP hH hX hD hA hS1 hS2 hT).le (decodeTicks_le p h)

/-- Decode the slot `q` on `Qc`: `q/2` and `q%2` arrive in unary on the empty `G` and `Y`. -/
def decodeSlot (Qc Y E G S1 S2 R T : K) : Flow K :=
  .seq (copyAll Qc Y T) (.seq (put E true) (.seq (put E true)
    (.seq (divLoop Y E G S1 S2 R) (dropAll E))))

/-- A bound on the slot decoding. -/
def slotCost (q : ℕ) : ℕ := (2*q+2) + 1 + 1 + divCost q 2 + 3

def decodeSlotTicks (q : ℕ) := (2*q+2) + 1 + 1 + divLoopTicks q 2 + 3

theorem decodeSlotTicks_le (q : ℕ) : decodeSlotTicks q ≤ slotCost q := by
  unfold decodeSlotTicks slotCost
  have := divLoopTicks_le (x := q) (d := 2) (by omega)
  omega

theorem decodeSlot_exact {Qc Y E G S1 S2 R T : K} (hn : [Qc,Y,E,G,S1,S2,R,T].Nodup)
    {q : ℕ} {s : Store K} (hQ : s Qc = unary q) (hY : s Y = []) (hE : s E = []) (hG : s G = [])
    (hS1 : s S1 = []) (hS2 : s S2 = []) (hT : s T = []) :
    Runs (decodeSlot Qc Y E G S1 S2 R T) s
      (s[Y ↦ unary (q % 2)][G ↦ unary (q / 2)]) (decodeSlotTicks q) := by
  have h' := hn
  nodup_ne h'
  have r1 : Runs (copyAll Qc Y T) s (s[Y ↦ unary q]) (2*q+2) :=
    (copyAll_runs (X := Qc) (Y := Y) (T := T) (by assumption) (by assumption) (by assumption)
      hT).congr (by simp [hQ,hY]) (by simp [hQ])
  have r2 : Runs (put E true) (s[Y ↦ unary q]) (s[Y ↦ unary q][E ↦ unary 1]) 1 :=
    (put_runs E true _).congr (by simp [*,unary_succ]) rfl
  have r3 : Runs (put E true) (s[Y ↦ unary q][E ↦ unary 1]) (s[Y ↦ unary q][E ↦ unary 2]) 1 :=
    (put_runs E true _).congr (by simp [unary_succ]) rfl
  have r4 := divLoop_exact (X := Y) (D := E) (A := G) (X' := S1) (D' := S2) (R := R)
    (by nodup_intro) (x := q) (d := 2) (by omega) (s := s[Y ↦ unary q][E ↦ unary 2])
    (by simp [*]) (by simp) (by simp [*]) (by simp [*])
  have r5 := dropAll_eq (A := E) (unary 2)
    (s := s[Y ↦ unary q][E ↦ unary 2][Y ↦ unary (q % 2)]
      [G ↦ unary (q / 2) ++ s[Y ↦ unary q][E ↦ unary 2] G]) (by simp [*])
  refine (r1.seq (r2.seq (r3.seq (r4.seq r5)))).congr ?_
    (by simp only [decodeSlotTicks,length_unary,Nat.add_assoc])
  funext k
  chain_at k [Y,E,G]

theorem decodeSlot_runs {Qc Y E G S1 S2 R T : K} (hn : [Qc,Y,E,G,S1,S2,R,T].Nodup)
    {q : ℕ} {s : Store K} (hQ : s Qc = unary q) (hY : s Y = []) (hE : s E = []) (hG : s G = [])
    (hS1 : s S1 = []) (hS2 : s S2 = []) (hT : s T = []) :
    RunsLE (decodeSlot Qc Y E G S1 S2 R T) s
      (s[Y ↦ unary (q % 2)][G ↦ unary (q / 2)]) (slotCost q) :=
  (decodeSlot_exact hn hQ hY hE hG hS1 hS2 hT).le (decodeSlotTicks_le q)

theorem unary_append_unary (a b : ℕ) (l : List Bool) :
    unary a ++ (unary b ++ l) = unary (b + a) ++ l := by
  rw [← List.append_assoc,← unary_add,Nat.add_comm]

/-- The failed conditions of an outsider type with end points `a` and `b` in a slot with parity
`y` and half `g`, for the core length `h`: an even slot, `a > g` and `b + g > h`. -/
def failures (y a g b h : ℕ) : ℕ :=
  (if y = 0 then 1 else 0) + (if g < a then 1 else 0) + (if h < g + b then 1 else 0)

/-- Count on `Bad` the failed conditions of the outsider type with end points `a` on `A` and
`b` on `X`, for the parity on `Y`, the half `g` on `G` and the core length on `H`. `X`
receives `g` in addition. -/
def outChecks (Y A G X H S1 S2 R Bad T : K) : Flow K :=
  .seq (.test (emptyCode Y) (put Bad true) .nop)
    (.seq (cmpFlow A G S1 S2 R (· == .gt)) (.seq (countBit R Bad)
      (.seq (copyAll G X T) (.seq (cmpFlow X H S1 S2 R (· == .gt)) (countBit R Bad)))))

/-- A bound on the condition checks. -/
def checksCost (a g h : ℕ) : ℕ := 2 + (3*a+3) + 2 + (2*g+2) + (3*h+3) + 2

private theorem countBit_exact {R Bad : K} (hRB : R ≠ Bad) (b : Bool) {s : Store K}
    {r : List Bool} (hR : s R = b :: r) :
    Runs (countBit R Bad) s (s[R ↦ r][Bad ↦ unary (if b then 1 else 0) ++ s Bad])
      ((if b then 1 else 0) + 1) := by
  cases b with
  | true =>
    have e : execute (popCode R) s = (some true,s[R ↦ r]) := by simp [popCode,execute,hR]
    refine (Runs.yes e (put_runs Bad true _)).congr ?_ rfl
    simp [hRB.symm,unary_succ]
  | false =>
    have e : execute (popCode R) s = (some false,s[R ↦ r]) := by simp [popCode,execute,hR]
    refine (Runs.no e Runs.nop).congr ?_ rfl
    change s[R ↦ r] = s[R ↦ r][Bad ↦ s Bad]
    symm
    apply Function.update_eq_self_iff.mpr
    rw [Function.update_of_ne hRB.symm]

/-- Three tests, one push for each failure, two comparisons and a copy. -/
def checksTicks (y a g b h : ℕ) :=
  3 + failures y a g b h + (3*min a g+3) + (2*g+2) + (3*min (g+b) h+3)

private theorem failures_le (y a g b h : ℕ) : failures y a g b h ≤ 3 := by
  unfold failures
  split_ifs <;> omega

theorem checksTicks_le (y a g b h : ℕ) : checksTicks y a g b h ≤ checksCost a g h := by
  unfold checksTicks checksCost
  have := failures_le y a g b h
  omega

theorem outChecks_exact {Y A G X H S1 S2 R Bad T : K} (hn : [Y,A,G,X,H,S1,S2,R,Bad,T].Nodup)
    {y a g b h : ℕ} {s : Store K} (hY : s Y = unary y) (hA : s A = unary a)
    (hG : s G = unary g) (hX : s X = unary b) (hH : s H = unary h) (hS1 : s S1 = [])
    (hS2 : s S2 = []) (hT : s T = []) :
    Runs (outChecks Y A G X H S1 S2 R Bad T) s
      (s[X ↦ unary (g+b)][Bad ↦ unary (failures y a g b h) ++ s Bad]) (checksTicks y a g b h) := by
  have h' := hn
  nodup_ne h'
  obtain ⟨f1,hf1⟩ : ∃ f, f = if y = 0 then 1 else 0 := ⟨_,rfl⟩
  obtain ⟨f2,hf2⟩ : ∃ f, f = if g < a then 1 else 0 := ⟨_,rfl⟩
  obtain ⟨f3,hf3⟩ : ∃ f, f = if h < g + b then 1 else 0 := ⟨_,rfl⟩
  have ef : failures y a g b h = f1 + f2 + f3 := by rw [hf1,hf2,hf3]; rfl
  have r1 : Runs (.test (emptyCode Y) (put Bad true) .nop) s (s[Bad ↦ unary f1 ++ s Bad]) (f1+1) := by
    by_cases hy : y = 0
    · have e : execute (emptyCode Y) s = (some true,s) := by
        rw [emptyCode_unary hY]
        simp [hy]
      refine (Runs.yes e (put_runs Bad true s)).congr ?_ (by simp [hf1,hy])
      simp [hf1,hy,unary_succ]
    · have e : execute (emptyCode Y) s = (some false,s) := by
        rw [emptyCode_unary hY]
        simp [hy]
      refine (Runs.no e Runs.nop).congr ?_ (by simp [hf1,hy])
      rw [hf1,if_neg hy]
      exact (Function.update_eq_self Bad s).symm
  have c1 : CmpRegs A G S1 S2 R := ⟨by assumption,by assumption,by assumption,by assumption,
    by assumption,by assumption,by assumption,by assumption,by assumption,by assumption⟩
  have c2 : CmpRegs X H S1 S2 R := ⟨by assumption,by assumption,by assumption,by assumption,
    by assumption,by assumption,by assumption,by assumption,by assumption,by assumption⟩
  have r2 : Runs (cmpFlow A G S1 S2 R (· == .gt)) (s[Bad ↦ unary f1 ++ s Bad])
      (s[Bad ↦ unary f1 ++ s Bad][R ↦ decide (g < a) :: s R]) (3*min a g+3) := by
    refine (cmpFlow_runs c1 (· == .gt) (x := a) (y := g) (by simp [*]) (by simp [*])
      (by simp [*]) (by simp [*])).congr ?_ rfl
    rw [compare_eq_gt']
    simp [*]
  have r3 : Runs (countBit R Bad) (s[Bad ↦ unary f1 ++ s Bad][R ↦ decide (g < a) :: s R])
      (s[Bad ↦ unary (f1+f2) ++ s Bad]) (f2+1) := by
    refine (countBit_exact (by assumption) (decide (g < a)) (r := s R) (by simp)).congr ?_
      (by simp [hf2])
    have ua := unary_append_unary
    have e2 : (if decide (g < a) = true then 1 else 0) = f2 := by rw [hf2]; simp
    funext k
    simp only [e2]
    chain_at k [R,Bad]
  have r4 : Runs (copyAll G X T) (s[Bad ↦ unary (f1+f2) ++ s Bad])
      (s[Bad ↦ unary (f1+f2) ++ s Bad][X ↦ unary (g+b)]) (2*g+2) :=
    (copyAll_runs (X := G) (Y := X) (T := T) (by assumption) (by assumption) (by assumption)
      (by simp [*])).congr (by simp [*,unary_add]) (by simp [*])
  have r5 : Runs (cmpFlow X H S1 S2 R (· == .gt))
      (s[Bad ↦ unary (f1+f2) ++ s Bad][X ↦ unary (g+b)])
      (s[Bad ↦ unary (f1+f2) ++ s Bad][X ↦ unary (g+b)][R ↦ decide (h < g+b) :: s R])
      (3*min (g+b) h+3) := by
    refine (cmpFlow_runs c2 (· == .gt) (x := g+b) (y := h) (by simp [*]) (by simp [*])
      (by simp [*]) (by simp [*])).congr ?_ rfl
    rw [compare_eq_gt']
    simp [*]
  have r6 : Runs (countBit R Bad)
      (s[Bad ↦ unary (f1+f2) ++ s Bad][X ↦ unary (g+b)][R ↦ decide (h < g+b) :: s R])
      (s[X ↦ unary (g+b)][Bad ↦ unary (failures y a g b h) ++ s Bad]) (f3+1) := by
    refine (countBit_exact (by assumption) (decide (h < g+b)) (r := s R) (by simp)).congr ?_
      (by simp [hf3])
    have ua := unary_append_unary
    have e3 : (if decide (h < g+b) = true then 1 else 0) = f3 := by rw [hf3]; simp
    funext k
    simp only [e3,ef]
    chain_at k [R,Bad,X]
  exact (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq r6))))).congr rfl
    (by unfold checksTicks; rw [ef]; omega)

theorem outChecks_runs {Y A G X H S1 S2 R Bad T : K} (hn : [Y,A,G,X,H,S1,S2,R,Bad,T].Nodup)
    {y a g b h : ℕ} {s : Store K} (hY : s Y = unary y) (hA : s A = unary a)
    (hG : s G = unary g) (hX : s X = unary b) (hH : s H = unary h) (hS1 : s S1 = [])
    (hS2 : s S2 = []) (hT : s T = []) :
    RunsLE (outChecks Y A G X H S1 S2 R Bad T) s
      (s[X ↦ unary (g+b)][Bad ↦ unary (failures y a g b h) ++ s Bad]) (checksCost a g h) :=
  (outChecks_exact hn hY hA hG hX hH hS1 hS2 hT).le (checksTicks_le y a g b h)

/-- Count on `Bad` a failure when the slot on `Qc` is not `2(p+1)` for the core type `p`
on `Pc`. -/
def coreCheck (Pc Qc N S1 S2 R Bad T : K) : Flow K :=
  .seq (copyAll Pc N T) (.seq (copyAll Pc N T) (.seq (put N true) (.seq (put N true)
    (.seq (cmpFlow Qc N S1 S2 R (· != .eq)) (.seq (countBit R Bad) (dropAll N))))))

/-- A bound on the core check. -/
def coreCost (q p : ℕ) : ℕ := (2*p+2) + (2*p+2) + 1 + 1 + (3*q+3) + 2 + (2*p+3)

def coreTicks (q p : ℕ) :=
  (2*p+2) + (2*p+2) + 1 + 1 + (3*min q (2*(p+1))+3) +
    ((if q = 2*(p+1) then 0 else 1) + 1) + (2*p+3)

theorem coreTicks_le (q p : ℕ) : coreTicks q p ≤ coreCost q p := by
  unfold coreTicks coreCost
  split_ifs <;> omega

theorem coreCheck_exact {Pc Qc N S1 S2 R Bad T : K} (hn : [Pc,Qc,N,S1,S2,R,Bad,T].Nodup)
    {q p : ℕ} {s : Store K} (hP : s Pc = unary p) (hQ : s Qc = unary q) (hN : s N = [])
    (hS1 : s S1 = []) (hS2 : s S2 = []) (hT : s T = []) :
    Runs (coreCheck Pc Qc N S1 S2 R Bad T) s
      (s[Bad ↦ unary (if q = 2*(p+1) then 0 else 1) ++ s Bad]) (coreTicks q p) := by
  have h' := hn
  nodup_ne h'
  have r1 : Runs (copyAll Pc N T) s (s[N ↦ unary p]) (2*p+2) :=
    (copyAll_runs (X := Pc) (Y := N) (T := T) (by assumption) (by assumption) (by assumption)
      hT).congr (by simp [hP,hN]) (by simp [hP])
  have r2 : Runs (copyAll Pc N T) (s[N ↦ unary p]) (s[N ↦ unary (p+p)]) (2*p+2) :=
    (copyAll_runs (X := Pc) (Y := N) (T := T) (by assumption) (by assumption) (by assumption)
      (by simp [*])).congr (by simp [*,unary_add]) (by simp [*])
  have r3 : Runs (put N true) (s[N ↦ unary (p+p)]) (s[N ↦ unary (p+p+1)]) 1 :=
    (put_runs N true _).congr (by simp [unary_succ]) rfl
  have r4 : Runs (put N true) (s[N ↦ unary (p+p+1)]) (s[N ↦ unary (2*(p+1))]) 1 :=
    (put_runs N true _).congr (by simp [← unary_succ]; ring_nf) rfl
  have c1 : CmpRegs Qc N S1 S2 R := ⟨by assumption,by assumption,by assumption,by assumption,
    by assumption,by assumption,by assumption,by assumption,by assumption,by assumption⟩
  have r5 : Runs (cmpFlow Qc N S1 S2 R (· != .eq)) (s[N ↦ unary (2*(p+1))])
      (s[N ↦ unary (2*(p+1))][R ↦ decide (q ≠ 2*(p+1)) :: s R]) (3*min q (2*(p+1))+3) := by
    refine (cmpFlow_runs c1 (· != .eq) (x := q) (y := 2*(p+1)) (by simp [*]) (by simp)
      (by simp [*]) (by simp [*])).congr ?_ rfl
    rw [compare_ne_eq]
    simp [*]
  have r6 : Runs (countBit R Bad) (s[N ↦ unary (2*(p+1))][R ↦ decide (q ≠ 2*(p+1)) :: s R])
      (s[N ↦ unary (2*(p+1))][Bad ↦ unary (if q = 2*(p+1) then 0 else 1) ++ s Bad])
      ((if q = 2*(p+1) then 0 else 1) + 1) := by
    refine (countBit_exact (by assumption) (decide (q ≠ 2*(p+1))) (r := s R) (by simp)).congr
      ?_ (by by_cases hq : q = 2*(p+1) <;> simp [hq])
    have e : (if decide (q ≠ 2*(p+1)) = true then 1 else 0) =
        (if q = 2*(p+1) then 0 else 1) := by
      by_cases hq : q = 2*(p+1) <;> simp [hq]
    funext k
    simp only [e]
    chain_at k [R,Bad,N]
  have r7 := dropAll_eq (A := N) (unary (2*(p+1)))
    (s := s[N ↦ unary (2*(p+1))][Bad ↦ unary (if q = 2*(p+1) then 0 else 1) ++ s Bad])
    (by simp [*])
  refine (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq r7)))))).congr ?_
    (by simp only [coreTicks,length_unary]; omega)
  funext k
  chain_at k [N,Bad]

theorem coreCheck_runs {Pc Qc N S1 S2 R Bad T : K} (hn : [Pc,Qc,N,S1,S2,R,Bad,T].Nodup)
    {q p : ℕ} {s : Store K} (hP : s Pc = unary p) (hQ : s Qc = unary q) (hN : s N = [])
    (hS1 : s S1 = []) (hS2 : s S2 = []) (hT : s T = []) :
    RunsLE (coreCheck Pc Qc N S1 S2 R Bad T) s
      (s[Bad ↦ unary (if q = 2*(p+1) then 0 else 1) ++ s Bad]) (coreCost q p) :=
  (coreCheck_exact hn hP hQ hN hS1 hS2 hT).le (coreTicks_le q p)

/-- Push on `Out` the word of one at the unary width on `Wd` when `Bad` is empty and the word
of zero otherwise, and clear `Bad`. -/
def emit (Bad Wd Wd' Acc Out T : K) : Flow K :=
  .seq (.test (emptyCode Bad) (oneWord Wd Wd' Acc) (zeroWord Wd Wd' Acc))
    (.seq (moveWord Acc Out T) (dropAll Bad))

/-- A bound on the emitter at width `W+1` with `k` failures. -/
def emitCost (W k : ℕ) : ℕ := (3*W+8) + (2*(W+1)+2) + (k+1)

/-- Writing one takes two more instructions than writing zero. -/
def emitTicks (W k : ℕ) :=
  (if k = 0 then 3*W+8 else 3*W+6) + (2*(W+1)+2) + (k+1)

theorem emitTicks_le (W k : ℕ) : emitTicks W k ≤ emitCost W k := by
  unfold emitTicks emitCost
  split_ifs <;> omega

theorem emit_exact {Bad Wd Wd' Acc Out T : K} (hn : [Bad,Wd,Wd',Acc,Out,T].Nodup) (W k : ℕ)
    {s : Store K} (hB : s Bad = unary k) (hW : s Wd = unary (W+1)) (hW' : s Wd' = [])
    (hA : s Acc = []) (hT : s T = []) :
    Runs (emit Bad Wd Wd' Acc Out T) s
      (s[Bad ↦ []][Out ↦ enc (W+1) (if k = 0 then 1 else 0) ++ s Out]) (emitTicks W k) := by
  have h' := hn
  nodup_ne h'
  have r1 : Runs (.test (emptyCode Bad) (oneWord Wd Wd' Acc) (zeroWord Wd Wd' Acc)) s
      (s[Acc ↦ enc (W+1) (if k = 0 then 1 else 0)]) (if k = 0 then 3*W+8 else 3*W+6) := by
    by_cases hk : k = 0
    · have e : execute (emptyCode Bad) s = (some true,s) := by
        rw [emptyCode_unary hB]
        simp [hk]
      refine (Runs.yes e (oneWord_runs (W := Wd) (W' := Wd') (A := Acc) (by nodup_intro) W
        hW hW' hA)).congr ?_ (by rw [if_pos hk])
      simp [hk]
    · have e : execute (emptyCode Bad) s = (some false,s) := by
        rw [emptyCode_unary hB]
        simp [hk]
      refine (Runs.no e (zeroWord_runs (W := Wd) (W' := Wd') (A := Acc) (by nodup_intro) (W+1)
        hW hW')).congr ?_ (by rw [if_neg hk]; omega)
      simp [hk,hA,enc_zero]
  have r2 := moveWord_runs (A := Acc) (B := Out) (T := T) (by nodup_intro)
    (enc (W+1) (if k = 0 then 1 else 0)) (s := s[Acc ↦ enc (W+1) (if k = 0 then 1 else 0)])
    (by simp) (by simp [*])
  have r3 := dropAll_eq (A := Bad) (unary k)
    (s := s[Acc ↦ enc (W+1) (if k = 0 then 1 else 0)][Acc ↦ []]
      [Out ↦ enc (W+1) (if k = 0 then 1 else 0) ++
        s[Acc ↦ enc (W+1) (if k = 0 then 1 else 0)] Out]) (by simp [*])
  refine (r1.seq (r2.seq r3)).congr ?_
    (by simp only [emitTicks,length_unary,enc_length,Nat.add_assoc])
  funext k'
  chain_at k' [Acc,Out,Bad]

theorem emit_runs {Bad Wd Wd' Acc Out T : K} (hn : [Bad,Wd,Wd',Acc,Out,T].Nodup) (W k : ℕ)
    {s : Store K} (hB : s Bad = unary k) (hW : s Wd = unary (W+1)) (hW' : s Wd' = [])
    (hA : s Acc = []) (hT : s T = []) :
    RunsLE (emit Bad Wd Wd' Acc Out T) s
      (s[Bad ↦ []][Out ↦ enc (W+1) (if k = 0 then 1 else 0) ++ s Out]) (emitCost W k) :=
  (emit_exact hn W k hB hW hW' hA hT).le (emitTicks_le W k)

/-! ### The zero-one entry -/

theorem failures_eq {h q p : ℕ} (hq : q < 2*h+2) (hp : h ≤ p) :
    (if failures (q % 2) ((p-h)/(h+1)) (q/2) ((p-h)%(h+1)) h = 0 then (1:ℤ) else 0) =
      Grid.acceptZ h q p := by
  have hnp : ¬ p < h := by omega
  have hg : q/2 ≤ h := by omega
  have key : failures (q % 2) ((p-h)/(h+1)) (q/2) ((p-h)%(h+1)) h = 0 ↔
      (q % 2 = 1 ∧ (p-h)/(h+1) ≤ q/2 ∧ (p-h)%(h+1) ≤ h - q/2) := by
    generalize (p-h)/(h+1) = a
    generalize (p-h)%(h+1) = b
    unfold failures
    constructor
    · intro hf
      split_ifs at hf <;> omega
    · rintro ⟨h1,h2,h3⟩
      split_ifs <;> omega
  unfold Grid.acceptZ
  simp only [hnp,↓reduceIte,key]

theorem core_eq {h q p : ℕ} (hp : p < h) :
    (if (if q = 2*(p+1) then 0 else 1) = 0 then (1:ℤ) else 0) = Grid.acceptZ h q p := by
  unfold Grid.acceptZ
  by_cases hq : q = 2*(p+1) <;> simp [hp,hq]

/-- The entry of the zero-one table: decide whether the type on `Pc` is an outsider for the
core length on `H`, count the failed conditions of the slot on `Qc` on `Bad` and push the
word of the entry on `Out` at the unary width on `Wd`. -/
def acceptEntry (Pc Qc H Out Wd Wd' X D A Y N G S1 S2 R Bad Acc T : K) : Flow K :=
  .seq (cmpFlow H Pc S1 S2 R (· != .gt))
    (.seq (.test (popCode R)
        (.seq (decodeType Pc H X D A S1 S2 R T) (.seq (decodeSlot Qc Y N G S1 S2 R T)
          (.seq (outChecks Y A G X H S1 S2 R Bad T)
            (.seq (dropAll X) (.seq (dropAll A) (.seq (dropAll Y) (dropAll G)))))))
        (coreCheck Pc Qc N S1 S2 R Bad T))
      (emit Bad Wd Wd' Acc Out T))

/-- A bound on the zero-one entry at width `W+1` for the core length `h`, the slot `q` and
the type `p`. -/
def acceptCost (W h q p : ℕ) : ℕ :=
  (3*h+3) + ((decodeCost p h + slotCost q + checksCost p q h + (q+h+1) + (p+1) + 2 + (q+1)) +
    coreCost q p + 1) + emitCost W 3

def acceptFailures (h q p : ℕ) :=
  if h ≤ p then failures (q%2) ((p-h)/(h+1)) (q/2) ((p-h)%(h+1)) h
  else if q = 2*(p+1) then 0 else 1

/-- The outsider path drains the modified upper endpoint, lower
endpoint, parity and gap. The core path uses only a slot comparison. -/
def acceptBodyTicks (h q p : ℕ) :=
  if h ≤ p then
    let a := (p-h)/(h+1)
    let b := (p-h)%(h+1)
    let g := q/2
    let y := q%2
    decodeTicks p h + decodeSlotTicks q + checksTicks y a g b h +
      (g+b+1) + (a+1) + (y+1) + (g+1)
  else coreTicks q p

def acceptTicks (W h q p : ℕ) :=
  (3*min h p+3) + ((acceptBodyTicks h q p + 1) + emitTicks W (acceptFailures h q p))

theorem acceptTicks_le (W h q p : ℕ) : acceptTicks W h q p ≤ acceptCost W h q p := by
  have count : acceptFailures h q p ≤ 3 := by
    unfold acceptFailures
    split
    · exact failures_le _ _ _ _ _
    · split <;> omega
  have drain : emitTicks W (acceptFailures h q p) ≤ emitCost W 3 := by
    refine (emitTicks_le _ _).trans ?_
    unfold emitCost
    omega
  unfold acceptTicks acceptCost
  by_cases hp : h ≤ p
  · simp only [acceptBodyTicks,if_pos hp]
    have hb : (p-h)%(h+1) < h+1 := Nat.mod_lt _ (by omega)
    have ha : (p-h)/(h+1) ≤ p := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    have hm : q%2 < 2 := Nat.mod_lt _ (by omega)
    have hg : q/2 ≤ q := Nat.div_le_self _ _
    have chk : checksCost ((p-h)/(h+1)) (q/2) h ≤ checksCost p q h := by
      unfold checksCost
      omega
    have tests := (checksTicks_le (q%2) ((p-h)/(h+1)) (q/2) ((p-h)%(h+1)) h).trans chk
    have typeTime := decodeTicks_le p h
    have slotTime := decodeSlotTicks_le q
    omega
  · rw [acceptBodyTicks,if_neg hp]
    have core := coreTicks_le q p
    omega

theorem acceptEntry_exact {Pc Qc H Out Wd Wd' X D A Y N G S1 S2 R Bad Acc T : K}
    (hn : [Pc,Qc,H,Out,Wd,Wd',X,D,A,Y,N,G,S1,S2,R,Bad,Acc,T].Nodup) (W h q p : ℕ)
    (hq : q < 2*h+2) {s : Store K} (hP : s Pc = unary p) (hQ : s Qc = unary q)
    (hH : s H = unary h) (hW : s Wd = unary (W+1)) (hW' : s Wd' = []) (hX : s X = [])
    (hD : s D = []) (hA : s A = []) (hY : s Y = []) (hN : s N = []) (hG : s G = [])
    (hS1 : s S1 = []) (hS2 : s S2 = []) (hB : s Bad = []) (hAcc : s Acc = [])
    (hT : s T = []) :
    Runs (acceptEntry Pc Qc H Out Wd Wd' X D A Y N G S1 S2 R Bad Acc T) s
      (s[Out ↦ enc (W+1) (Grid.acceptZ h q p) ++ s Out]) (acceptTicks W h q p) := by
  have h' := hn
  nodup_ne h'
  have c0 : CmpRegs H Pc S1 S2 R := ⟨by assumption,by assumption,by assumption,by assumption,
    by assumption,by assumption,by assumption,by assumption,by assumption,by assumption⟩
  have r0 : Runs (cmpFlow H Pc S1 S2 R (· != .gt)) s (s[R ↦ decide (h ≤ p) :: s R])
      (3*min h p+3) := by
    refine (cmpFlow_runs c0 (· != .gt) hH hP hS1 hS2).congr ?_ rfl
    rw [compare_ne_gt]
  obtain ⟨k,hkCount,hkz,rb⟩ : ∃ k, k = acceptFailures h q p ∧
      (if k = 0 then (1:ℤ) else 0) = Grid.acceptZ h q p ∧
      Runs (.test (popCode R)
        (.seq (decodeType Pc H X D A S1 S2 R T) (.seq (decodeSlot Qc Y N G S1 S2 R T)
          (.seq (outChecks Y A G X H S1 S2 R Bad T)
            (.seq (dropAll X) (.seq (dropAll A) (.seq (dropAll Y) (dropAll G)))))))
        (coreCheck Pc Qc N S1 S2 R Bad T)) (s[R ↦ decide (h ≤ p) :: s R]) (s[Bad ↦ unary k])
        (acceptBodyTicks h q p + 1) := by
    by_cases hp : h ≤ p
    · obtain ⟨k,hk⟩ : ∃ k, failures (q%2) ((p-h)/(h+1)) (q/2) ((p-h)%(h+1)) h = k := ⟨_,rfl⟩
      refine ⟨k,?_,by rw [← hk]; exact failures_eq hq hp,?_⟩
      · rw [← hk,acceptFailures,if_pos hp]
      have e : execute (popCode R) (s[R ↦ decide (h ≤ p) :: s R]) = (some true,s) := by
        simp [popCode,execute,hp]
      have r1 := decodeType_exact (Pc := Pc) (H := H) (X := X) (D := D) (A := A) (S1 := S1)
        (S2 := S2) (R := R) (T := T) (by nodup_intro) hP hH hX hD hA hS1 hS2 hT
      have r2 := decodeSlot_exact (Qc := Qc) (Y := Y) (E := N) (G := G) (S1 := S1) (S2 := S2)
        (R := R) (T := T) (by nodup_intro) (q := q)
        (s := s[X ↦ unary ((p-h) % (h+1))][A ↦ unary ((p-h) / (h+1))])
        (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*])
        (by simp [*])
      have r3 := outChecks_exact (Y := Y) (A := A) (G := G) (X := X) (H := H) (S1 := S1)
        (S2 := S2) (R := R) (Bad := Bad) (T := T) (by nodup_intro)
        (y := q%2) (a := (p-h)/(h+1)) (g := q/2) (b := (p-h)%(h+1)) (h := h)
        (s := s[X ↦ unary ((p-h) % (h+1))][A ↦ unary ((p-h) / (h+1))]
          [Y ↦ unary (q % 2)][G ↦ unary (q / 2)])
        (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*])
        (by simp [*]) (by simp [*])
      rw [hk] at r3
      have r3' : Runs (outChecks Y A G X H S1 S2 R Bad T)
          (s[X ↦ unary ((p-h) % (h+1))][A ↦ unary ((p-h) / (h+1))]
            [Y ↦ unary (q % 2)][G ↦ unary (q / 2)])
          (s[X ↦ unary ((p-h) % (h+1))][A ↦ unary ((p-h) / (h+1))]
            [Y ↦ unary (q % 2)][G ↦ unary (q / 2)][X ↦ unary (q/2 + (p-h)%(h+1))]
            [Bad ↦ unary k]) (checksTicks (q%2) ((p-h)/(h+1)) (q/2) ((p-h)%(h+1)) h) :=
        r3.congr (by simp [*]) rfl
      have r4 := dropAll_eq (A := X) (unary (q/2 + (p-h)%(h+1)))
        (s := s[X ↦ unary ((p-h) % (h+1))][A ↦ unary ((p-h) / (h+1))]
            [Y ↦ unary (q % 2)][G ↦ unary (q / 2)][X ↦ unary (q/2 + (p-h)%(h+1))]
            [Bad ↦ unary k]) (by simp [*])
      have r5 := dropAll_eq (A := A) (unary ((p-h)/(h+1)))
        (s := s[X ↦ unary ((p-h) % (h+1))][A ↦ unary ((p-h) / (h+1))]
            [Y ↦ unary (q % 2)][G ↦ unary (q / 2)][X ↦ unary (q/2 + (p-h)%(h+1))]
            [Bad ↦ unary k][X ↦ []]) (by simp [*])
      have r6 := dropAll_eq (A := Y) (unary (q%2))
        (s := s[X ↦ unary ((p-h) % (h+1))][A ↦ unary ((p-h) / (h+1))]
            [Y ↦ unary (q % 2)][G ↦ unary (q / 2)][X ↦ unary (q/2 + (p-h)%(h+1))]
            [Bad ↦ unary k][X ↦ []][A ↦ []]) (by simp [*])
      have r7 := dropAll_eq (A := G) (unary (q/2))
        (s := s[X ↦ unary ((p-h) % (h+1))][A ↦ unary ((p-h) / (h+1))]
            [Y ↦ unary (q % 2)][G ↦ unary (q / 2)][X ↦ unary (q/2 + (p-h)%(h+1))]
            [Bad ↦ unary k][X ↦ []][A ↦ []][Y ↦ []]) (by simp [*])
      have ro := r1.seq (r2.seq (r3'.seq (r4.seq (r5.seq (r6.seq r7)))))
      refine (Runs.yes e ro).congr ?_ (by
        simp only [acceptBodyTicks,if_pos hp,length_unary,Nat.add_assoc])
      funext z
      chain_at z [X,A,Y,G,Bad]
    · refine ⟨if q = 2*(p+1) then 0 else 1,by rw [acceptFailures,if_neg hp],
        core_eq (by omega),?_⟩
      have e : execute (popCode R) (s[R ↦ decide (h ≤ p) :: s R]) = (some false,s) := by
        simp [popCode,execute,hp]
      have r1 := coreCheck_exact (Pc := Pc) (Qc := Qc) (N := N) (S1 := S1) (S2 := S2) (R := R)
        (Bad := Bad) (T := T) (by nodup_intro) hP hQ hN hS1 hS2 hT
      refine (Runs.no e r1).congr ?_ (by rw [acceptBodyTicks,if_neg hp])
      simp [hB]
  have re := emit_exact (Bad := Bad) (Wd := Wd) (Wd' := Wd') (Acc := Acc) (Out := Out) (T := T)
    (by nodup_intro) W k (s := s[Bad ↦ unary k]) (by simp) (by simp [*]) (by simp [*])
    (by simp [*]) (by simp [*])
  refine (r0.seq (rb.seq re)).congr ?_ ?_
  · rw [hkz]
    funext z
    chain_at z [Bad,Out]
  · rw [hkCount,acceptTicks]

theorem acceptEntry_runs {Pc Qc H Out Wd Wd' X D A Y N G S1 S2 R Bad Acc T : K}
    (hn : [Pc,Qc,H,Out,Wd,Wd',X,D,A,Y,N,G,S1,S2,R,Bad,Acc,T].Nodup) (W h q p : ℕ)
    (hq : q < 2*h+2) {s : Store K} (hP : s Pc = unary p) (hQ : s Qc = unary q)
    (hH : s H = unary h) (hW : s Wd = unary (W+1)) (hW' : s Wd' = []) (hX : s X = [])
    (hD : s D = []) (hA : s A = []) (hY : s Y = []) (hN : s N = []) (hG : s G = [])
    (hS1 : s S1 = []) (hS2 : s S2 = []) (hB : s Bad = []) (hAcc : s Acc = [])
    (hT : s T = []) :
    RunsLE (acceptEntry Pc Qc H Out Wd Wd' X D A Y N G S1 S2 R Bad Acc T) s
      (s[Out ↦ enc (W+1) (Grid.acceptZ h q p) ++ s Out]) (acceptCost W h q p) :=
  (acceptEntry_exact hn W h q p hq hP hQ hH hW hW' hX hD hA hY hN hG hS1 hS2 hB hAcc hT).le
    (acceptTicks_le W h q p)

/-! ### Uniform entry bounds -/

theorem divCost_mono {x x' : ℕ} (d : ℕ) (hx : x ≤ x') : divCost x d ≤ divCost x' d := by
  unfold divCost
  have h1 : x / d ≤ x' / d := by gcongr
  have h2 := Nat.mul_le_mul h1 (le_refl ((d*(1+1)+d+2) + 1 + (3*d+3) + 1))
  omega

theorem acceptCost_mono (W h : ℕ) {q q' p p' : ℕ} (hq : q ≤ q') (hp : p ≤ p') :
    acceptCost W h q p ≤ acceptCost W h q' p' := by
  have d1 := divCost_mono (h+1) (Nat.sub_le_sub_right hp h)
  have d2 := divCost_mono 2 hq
  unfold acceptCost decodeCost slotCost checksCost coreCost
  omega

theorem powCost_mono (W : ℕ) {q q' p p' : ℕ} (hq : q ≤ q') (hp : p ≤ p') :
    powCost W q p ≤ powCost W q' p' := by
  have m1 := Nat.mul_le_mul (Nat.add_le_add_right hq 1) (le_refl (9*(W+1)+10))
  have m2 := Nat.mul_le_mul (Nat.add_le_add_right hp 1) (le_refl ((7*(W+1)+7+mulCost (W+1))+1))
  unfold powCost
  omega

/-! ### Laying down the tables -/

/-- The stacks of the table flows: the stacks of the grid filter, the core length `H`, the
number `Nv` of labels and the scratch stacks of the entries. -/
inductive Reg
  | grid (x : Grid.Reg)
  | H | Nv | Pc' | Qc' | Wd' | X | D | A | Y | N | N' | Hf | S1 | S2 | R | Bad | Acc | One | T
  | T' | lhs | rhs | aout | factor | saved | result | quo
  deriving DecidableEq

namespace Reg

/-- The number of types: the number of columns of the minor sweep. -/
abbrev Pc : Reg := .grid (.minor .Cn)
/-- The number of slots: the number of rows of the minor sweep. -/
abbrev Qc : Reg := .grid (.minor .Mz)
/-- The width of the words. -/
abbrev Wd : Reg := .grid (.minor (.det .wid))
/-- The zero-one table. -/
abbrev Dt : Reg := .grid .Dt
/-- The power table. -/
abbrev Bt : Reg := .grid .Bt

end Reg

section Tables
variable (r : Reg → K)

/-- The arithmetic unit of the table flows. -/
def alu : Wiring K := ⟨r .lhs,r .rhs,r .aout,r .factor,r .saved,r .result,r .quo⟩

/-- Lay down `2h+2` in unary on `Qc` and `h(h+3)` in unary on `Pc`, for the core length `h`
on `H`: the numbers of slots and of inactive types. -/
def counts : Flow K :=
  .seq (copyAll (r .H) (r .Qc) (r .T)) (.seq (copyAll (r .H) (r .Qc) (r .T))
    (.seq (put (r .Qc) true) (.seq (put (r .Qc) true)
      (.seq (copyAll (r .H) (r .N) (r .T)) (.seq (put (r .N) true) (.seq (put (r .N) true)
        (.seq (put (r .N) true) (.seq (times (r .N) (r .N') (copyAll (r .H) (r .Pc) (r .T)))
          (dropAll (r .N))))))))))

/-- The zero-one table on `Dt`. -/
def acceptTable : Flow K :=
  build (r .Pc) (r .Pc') (r .Qc) (r .Qc') (acceptEntry (r .Pc) (r .Qc) (r .H) (r .Dt) (r .Wd)
    (r .Wd') (r .X) (r .D) (r .A) (r .Y) (r .N) (r .Hf) (r .S1) (r .S2) (r .R) (r .Bad)
    (r .Acc) (r .T))

/-- The power table on `Bt`. -/
def powerTable : Flow K :=
  build (r .Pc) (r .Pc') (r .Qc) (r .Qc') (powEntry (alu r) (r .Pc) (r .Qc) (r .Bt) (r .Wd)
    (r .Wd') (r .N) (r .N') (r .One) (r .X) (r .Acc) (r .T) (r .T'))

/-- The counts and both tables of a core order. -/
def tables : Flow K := .seq (counts r) (.seq (acceptTable r) (powerTable r))

/-- Lay down the tables of a core order and run the grid filter on them. -/
def gridMask : Flow K := .seq (tables r) (Grid.filter fun x => r (.grid x))

end Tables

/-- A bound on the counts for the core length `h`. -/
def countsCost (h : ℕ) : ℕ :=
  (2*h+2) + (2*h+2) + 1 + 1 + (2*h+2) + 1 + 1 + 1 + ((h+3)*((2*h+2)+1)+(h+3)+2) + (h+4)

/-- A bound on the table flows at width `W+1` for the core length `h`. -/
def tablesCost (W h : ℕ) : ℕ :=
  countsCost h + buildCost (2*h+2) (h*(h+3)) (acceptCost W h (2*h+2) (h*(h+3))) +
    buildCost (2*h+2) (h*(h+3)) (powCost W (2*h+2) (h*(h+3)))

theorem types_pred (h : ℕ) : types h - 1 = h*(h+3) := by
  unfold types
  rw [show h + (h+1)*(h+1) = h*(h+3) + 1 by ring]
  rfl

variable {r : Reg → K}

/-- The start of the table flows: the core length on `H`, the width on `Wd`, the number of
grid points on the grid filter's counter, and every other stack but `Nv` empty. -/
structure Start (r : Reg → K) (h W G : ℕ) (s : Store K) : Prop where
  core : s (r .H) = unary h
  wid : s (r .Wd) = unary (W+1)
  gr : s (r (.grid .G)) = unary G
  empty : ∀ x, x ∉ [Reg.H,.Wd,.grid .G,.Nv] → s (r x) = []

theorem counts_exact (hr : Function.Injective r) {h W G : ℕ} {s : Store K}
    (hs : Start r h W G s) :
    Runs (counts r) s (s[r .Qc ↦ unary (2*h+2)][r .Pc ↦ unary (h*(h+3))]) (countsCost h) := by
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  have hH := hs.core
  have hQc : s (r .Qc) = [] := hs.empty _ (by decide)
  have hPc : s (r .Pc) = [] := hs.empty _ (by decide)
  have hN : s (r .N) = [] := hs.empty _ (by decide)
  have hN' : s (r .N') = [] := hs.empty _ (by decide)
  have hT : s (r .T) = [] := hs.empty _ (by decide)
  have r1 : Runs (copyAll (r .H) (r .Qc) (r .T)) s (s[r .Qc ↦ unary h]) (2*h+2) :=
    (copyAll_runs (ne (by decide)) (ne (by decide)) (ne (by decide)) hT).congr
      (by simp [hH,hQc]) (by simp [hH])
  have r2 : Runs (copyAll (r .H) (r .Qc) (r .T)) (s[r .Qc ↦ unary h]) (s[r .Qc ↦ unary (h+h)])
      (2*h+2) :=
    (copyAll_runs (ne (by decide)) (ne (by decide)) (ne (by decide))
      (by simp [ne,hT])).congr (by simp [ne,hH,unary_add]) (by simp [ne,hH])
  have r3 : Runs (put (r .Qc) true) (s[r .Qc ↦ unary (h+h)]) (s[r .Qc ↦ unary (h+h+1)]) 1 :=
    (put_runs _ true _).congr (by simp [unary_succ]) rfl
  have r4 : Runs (put (r .Qc) true) (s[r .Qc ↦ unary (h+h+1)]) (s[r .Qc ↦ unary (2*h+2)]) 1 :=
    (put_runs _ true _).congr (by simp [← unary_succ]; ring_nf) rfl
  set s4 := s[r .Qc ↦ unary (2*h+2)] with hs4
  have r5 : Runs (copyAll (r .H) (r .N) (r .T)) s4 (s4[r .N ↦ unary h]) (2*h+2) :=
    (copyAll_runs (ne (by decide)) (ne (by decide)) (ne (by decide))
      (by simp [s4,ne,hT])).congr (by simp [s4,ne,hH,hN]) (by simp [s4,ne,hH])
  have r6 : Runs (put (r .N) true) (s4[r .N ↦ unary h]) (s4[r .N ↦ unary (h+1)]) 1 :=
    (put_runs _ true _).congr (by simp [unary_succ]) rfl
  have r7 : Runs (put (r .N) true) (s4[r .N ↦ unary (h+1)]) (s4[r .N ↦ unary (h+2)]) 1 :=
    (put_runs _ true _).congr (by simp [unary_succ]) rfl
  have r8 : Runs (put (r .N) true) (s4[r .N ↦ unary (h+2)]) (s4[r .N ↦ unary (h+3)]) 1 :=
    (put_runs _ true _).congr (by simp [unary_succ]) rfl
  let S : ℕ → Store K := fun j =>
    s4[r .N ↦ unary (h+3-j)][r .N' ↦ unary j][r .Pc ↦ unary (j*h)]
  have r9 : Runs (times (r .N) (r .N') (copyAll (r .H) (r .Pc) (r .T))) (s4[r .N ↦ unary (h+3)])
      (s4[r .N ↦ unary (h+3)][r .Pc ↦ unary ((h+3)*h)]) ((h+3)*((2*h+2)+1)+(h+3)+2) := by
    have t := times_fixed (I := r .N) (I' := r .N') (p := copyAll (r .H) (r .Pc) (r .T))
      (ne (by decide)) (h+3) S (2*h+2) (fun j _ => by simp [S,ne]) (fun j _ => by simp [S,ne]) ?_
    · refine changeEnds t ?_ ?_
      · funext k
        simp only [S,s4,Nat.sub_zero,Nat.zero_mul]
        have u0 : unary 0 = [] := rfl
        by_cases k1 : k = r .N
        · simp [k1,ne]
        by_cases k2 : k = r .N'
        · simp [k2,ne,hN',u0]
        by_cases k3 : k = r .Pc
        · simp [k3,ne,hPc,u0]
        simp [Function.update_apply,k1,k2,k3]
      · funext k
        simp only [S,s4,Nat.sub_self]
        by_cases k1 : k = r .N
        · simp [k1,ne]
        by_cases k2 : k = r .N'
        · simp [k2,ne,hN']
        by_cases k3 : k = r .Pc
        · simp [k3,ne]
        simp [Function.update_apply,k1,k2,k3]
    · intro j _
      refine (copyAll_runs (ne (by decide)) (ne (by decide)) (ne (by decide))
        (by simp [S,s4,ne,hT])).congr ?_ (by simp [S,s4,ne,hH])
      have e1 : (j+1)*h = h + j*h := by ring
      funext k
      simp only [S,s4]
      by_cases k1 : k = r .N
      · simp [k1,ne]
        congr 1
        omega
      by_cases k2 : k = r .N'
      · simp [k2,ne]
      by_cases k3 : k = r .Pc
      · simp [k3,ne,hH,e1,unary_add]
      simp [Function.update_apply,k1,k2,k3]
  have r10 := dropAll_eq (A := r .N) (unary (h+3))
    (s := s4[r .N ↦ unary (h+3)][r .Pc ↦ unary ((h+3)*h)]) (by simp [ne])
  refine (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq (r9.seq
    r10))))))))).congr ?_ (by simp only [countsCost,length_unary]; omega)
  have e2 : (h+3)*h = h*(h+3) := Nat.mul_comm _ _
  funext k
  simp only [s4,e2]
  by_cases k1 : k = r .N
  · simp [k1,ne,hN]
  by_cases k2 : k = r .Pc
  · simp [k2,ne]
  by_cases k3 : k = r .Qc
  · simp [k3,ne]
  simp [k1,k2,k3]

theorem counts_runs (hr : Function.Injective r) {h W G : ℕ} {s : Store K}
    (hs : Start r h W G s) :
    RunsLE (counts r) s (s[r .Qc ↦ unary (2*h+2)][r .Pc ↦ unary (h*(h+3))]) (countsCost h) :=
  (counts_exact hr hs).le le_rfl

theorem acceptTable_exact (hr : Function.Injective r) {h W G : ℕ} {s : Store K}
    (hs : Start r h W G s) :
    Runs (acceptTable r) (s[r .Qc ↦ unary (2*h+2)][r .Pc ↦ unary (h*(h+3))])
      (s[r .Qc ↦ unary (2*h+2)][r .Pc ↦ unary (h*(h+3))]
        [r .Dt ↦ (Minor.pTable (2*h+2) (h*(h+3)) W (Grid.acceptZ h)).flatten])
      (buildTicks (2*h+2) (h*(h+3)) (acceptTicks W h)) := by
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  have hn5 : [r .Pc,r .Pc',r .Qc,r .Qc',r .Dt].Nodup := by
    have := (show [Reg.Pc,.Pc',.Qc,.Qc',.Dt].Nodup by decide).map hr
    simpa using this
  have hn : [r .Pc,r .Qc,r .H,r .Dt,r .Wd,r .Wd',r .X,r .D,r .A,r .Y,r .N,r .Hf,r .S1,r .S2,
      r .R,r .Bad,r .Acc,r .T].Nodup := by
    have := (show [Reg.Pc,.Qc,.H,.Dt,.Wd,.Wd',.X,.D,.A,.Y,.N,.Hf,.S1,.S2,.R,.Bad,.Acc,.T].Nodup
      by decide).map hr
    simpa using this
  have hH := hs.core
  have hW := hs.wid
  have hPc' : s (r .Pc') = [] := hs.empty _ (by decide)
  have hQc' : s (r .Qc') = [] := hs.empty _ (by decide)
  have hDt : s (r .Dt) = [] := hs.empty _ (by decide)
  have hWd' : s (r .Wd') = [] := hs.empty _ (by decide)
  have hX : s (r .X) = [] := hs.empty _ (by decide)
  have hD : s (r .D) = [] := hs.empty _ (by decide)
  have hA : s (r .A) = [] := hs.empty _ (by decide)
  have hY : s (r .Y) = [] := hs.empty _ (by decide)
  have hN : s (r .N) = [] := hs.empty _ (by decide)
  have hHf : s (r .Hf) = [] := hs.empty _ (by decide)
  have hS1 : s (r .S1) = [] := hs.empty _ (by decide)
  have hS2 : s (r .S2) = [] := hs.empty _ (by decide)
  have hBad : s (r .Bad) = [] := hs.empty _ (by decide)
  have hAcc : s (r .Acc) = [] := hs.empty _ (by decide)
  have hT : s (r .T) = [] := hs.empty _ (by decide)
  refine (build_exact hn5 (M := 2*h+2) (c := h*(h+3)) (e := acceptTicks W h)
    (fun q p => enc (W+1) (Grid.acceptZ h q p)) (by simp)
    (by simp [ne,hPc']) (by simp [ne]) (by simp [ne,hQc']) ?_).congr ?_ rfl
  · intro p _ q hq a b o
    refine (acceptEntry_exact hn W h q p (by omega) (by simp [ne]) (by simp [ne])
      (by simp [ne,hH]) (by simp [ne,hW]) (by simp [ne,hWd']) (by simp [ne,hX]) (by simp [ne,hD])
      (by simp [ne,hA]) (by simp [ne,hY]) (by simp [ne,hN]) (by simp [ne,hHf])
      (by simp [ne,hS1]) (by simp [ne,hS2]) (by simp [ne,hBad]) (by simp [ne,hAcc])
      (by simp [ne,hT])).congr ?_ rfl
    simp only [Function.update_self,Function.update_idem]
  · rw [Function.update_of_ne (ne (by decide)),Function.update_of_ne (ne (by decide)),hDt,
      List.append_nil]
    rfl

theorem acceptTable_runs (hr : Function.Injective r) {h W G : ℕ} {s : Store K}
    (hs : Start r h W G s) :
    RunsLE (acceptTable r) (s[r .Qc ↦ unary (2*h+2)][r .Pc ↦ unary (h*(h+3))])
      (s[r .Qc ↦ unary (2*h+2)][r .Pc ↦ unary (h*(h+3))]
        [r .Dt ↦ (Minor.pTable (2*h+2) (h*(h+3)) W (Grid.acceptZ h)).flatten])
      (buildCost (2*h+2) (h*(h+3)) (acceptCost W h (2*h+2) (h*(h+3)))) :=
  (acceptTable_exact hr hs).le (buildTicks_le fun p hp q hq =>
    (acceptTicks_le W h q p).trans (acceptCost_mono W h hq.le hp.le))

theorem powerTable_exact (hr : Function.Injective r) {h W G : ℕ} {s : Store K}
    (hs : Start r h W G s) (t : List Bool) :
    Runs (powerTable r) (s[r .Qc ↦ unary (2*h+2)][r .Pc ↦ unary (h*(h+3))][r .Dt ↦ t])
      (s[r .Qc ↦ unary (2*h+2)][r .Pc ↦ unary (h*(h+3))][r .Dt ↦ t]
        [r .Bt ↦ (Minor.pTable (2*h+2) (h*(h+3)) W Grid.powerZ).flatten])
      (buildTicks (2*h+2) (h*(h+3)) (powCost W)) := by
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  have hn5 : [r .Pc,r .Pc',r .Qc,r .Qc',r .Bt].Nodup := by
    have := (show [Reg.Pc,.Pc',.Qc,.Qc',.Bt].Nodup by decide).map hr
    simpa using this
  have hn : (r .Pc :: r .Qc :: r .Bt :: r .Wd :: r .Wd' :: r .N :: r .N' :: r .One :: r .X ::
      r .Acc :: r .T :: r .T' :: (alu r).list).Nodup := by
    have := (show [Reg.Pc,.Qc,.Bt,.Wd,.Wd',.N,.N',.One,.X,.Acc,.T,.T',.lhs,.rhs,.aout,.factor,
      .saved,.result,.quo].Nodup by decide).map hr
    simpa [alu,Wiring.list] using this
  have hW := hs.wid
  have hPc' : s (r .Pc') = [] := hs.empty _ (by decide)
  have hQc' : s (r .Qc') = [] := hs.empty _ (by decide)
  have hBt : s (r .Bt) = [] := hs.empty _ (by decide)
  have hWd' : s (r .Wd') = [] := hs.empty _ (by decide)
  have hN : s (r .N) = [] := hs.empty _ (by decide)
  have hN' : s (r .N') = [] := hs.empty _ (by decide)
  have hOne : s (r .One) = [] := hs.empty _ (by decide)
  have hX : s (r .X) = [] := hs.empty _ (by decide)
  have hAcc : s (r .Acc) = [] := hs.empty _ (by decide)
  have hT : s (r .T) = [] := hs.empty _ (by decide)
  have hT' : s (r .T') = [] := hs.empty _ (by decide)
  have hu : ∀ x ∈ [Reg.lhs,.rhs,.aout,.factor,.saved,.result,.quo], s (r x) = [] := by
    intro x hx
    exact hs.empty x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  refine (build_exact hn5 (M := 2*h+2) (c := h*(h+3)) (e := powCost W)
    (fun q p => enc (W+1) (Grid.powerZ q p)) (by simp [ne])
    (by simp [ne,hPc']) (by simp [ne]) (by simp [ne,hQc']) ?_).congr ?_ rfl
  · intro p _ q _ a b o
    have hc : (alu r).Clear (s[r .Qc ↦ unary (2*h+2)][r .Pc ↦ unary (h*(h+3))][r .Dt ↦ t]
        [r .Pc ↦ unary p][r .Pc' ↦ a][r .Qc ↦ unary q][r .Qc' ↦ b][r .Bt ↦ o]) := by
      intro A hA
      simp only [alu,Wiring.list,List.mem_cons,List.not_mem_nil,or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [ne,hu]
    refine (powEntry_exact (alu r) hn W q p (by simp [ne]) (by simp [ne]) (by simp [ne,hW])
      (by simp [ne,hWd']) (by simp [ne,hN]) (by simp [ne,hN']) (by simp [ne,hOne])
      (by simp [ne,hX]) (by simp [ne,hAcc]) (by simp [ne,hT]) (by simp [ne,hT']) hc).congr ?_ rfl
    simp only [Function.update_self,Function.update_idem]
  · rw [Function.update_of_ne (ne (by decide)),Function.update_of_ne (ne (by decide)),
      Function.update_of_ne (ne (by decide)),hBt,List.append_nil]
    rfl

theorem powerTable_runs (hr : Function.Injective r) {h W G : ℕ} {s : Store K}
    (hs : Start r h W G s) (t : List Bool) :
    RunsLE (powerTable r) (s[r .Qc ↦ unary (2*h+2)][r .Pc ↦ unary (h*(h+3))][r .Dt ↦ t])
      (s[r .Qc ↦ unary (2*h+2)][r .Pc ↦ unary (h*(h+3))][r .Dt ↦ t]
        [r .Bt ↦ (Minor.pTable (2*h+2) (h*(h+3)) W Grid.powerZ).flatten])
      (buildCost (2*h+2) (h*(h+3)) (powCost W (2*h+2) (h*(h+3)))) :=
  (powerTable_exact hr hs t).le (buildTicks_le fun p hp q hq =>
    powCost_mono W hq.le hp.le)

/-- Exact count of the two dimension counters and the two table traversals.
The powers may wrap at small widths without changing the count. -/
def tablesTicks (W h : ℕ) :=
  countsCost h + (buildTicks (2*h+2) (h*(h+3)) (acceptTicks W h) +
    buildTicks (2*h+2) (h*(h+3)) (powCost W))

theorem tablesTicks_le (W h : ℕ) : tablesTicks W h ≤ tablesCost W h := by
  unfold tablesTicks tablesCost
  rw [Nat.add_assoc (countsCost h)]
  refine Nat.add_le_add le_rfl (Nat.add_le_add (buildTicks_le ?_) (buildTicks_le ?_))
  · intro p hp q hq
    exact (acceptTicks_le W h q p).trans (acceptCost_mono W h hq.le hp.le)
  · intro p hp q hq
    exact powCost_mono W hq.le hp.le

theorem tables_exact (hr : Function.Injective r) {h W G : ℕ} {s : Store K}
    (hs : Start r h W G s) :
    Runs (tables r) s
      (s[r .Qc ↦ unary (2*h+2)][r .Pc ↦ unary (h*(h+3))]
        [r .Dt ↦ (Minor.pTable (2*h+2) (h*(h+3)) W (Grid.acceptZ h)).flatten]
        [r .Bt ↦ (Minor.pTable (2*h+2) (h*(h+3)) W Grid.powerZ).flatten])
      (tablesTicks W h) :=
  (counts_exact hr hs).seq ((acceptTable_exact hr hs).seq (powerTable_exact hr hs _))

theorem tables_runs (hr : Function.Injective r) {h W G : ℕ} {s : Store K}
    (hs : Start r h W G s) :
    RunsLE (tables r) s
      (s[r .Qc ↦ unary (2*h+2)][r .Pc ↦ unary (h*(h+3))]
        [r .Dt ↦ (Minor.pTable (2*h+2) (h*(h+3)) W (Grid.acceptZ h)).flatten]
        [r .Bt ↦ (Minor.pTable (2*h+2) (h*(h+3)) W Grid.powerZ).flatten])
      (tablesCost W h) :=
  (tables_exact hr hs).le (tablesTicks_le W h)

/-- After the tables the stacks are as the grid filter starts from. -/
theorem grid_start (hr : Function.Injective r) {h W G : ℕ} {s : Store K}
    (hs : Start r h W G s) :
    Grid.Start (fun x => r (.grid x)) (2*h+2) (h*(h+3)) W G (Grid.acceptZ h) Grid.powerZ
      (s[r .Qc ↦ unary (2*h+2)][r .Pc ↦ unary (h*(h+3))]
        [r .Dt ↦ (Minor.pTable (2*h+2) (h*(h+3)) W (Grid.acceptZ h)).flatten]
        [r .Bt ↦ (Minor.pTable (2*h+2) (h*(h+3)) W Grid.powerZ).flatten]) := by
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [ne]
  · simp [ne]
  · simp [ne,hs.wid]
  · intro x hx
    have h1 : x ≠ .Mz := fun e => hx (by simp [e])
    have h2 : x ≠ .Cn := fun e => hx (by simp [e])
    have h3 : x ≠ .det .wid := fun e => hx (by simp [e])
    rw [Function.update_of_ne (ne (by simp)),Function.update_of_ne (ne (by simp)),
      Function.update_of_ne (ne (by simpa using h2)),Function.update_of_ne (ne (by simpa using h1))]
    exact hs.empty _ (by simp [h3])
  · simp [ne]
  · simp
  · simp [ne,hs.gr]
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ne,hs.empty]

/-- The grid filter's bits after the tables. -/
def gridMaskCost (W h G : ℕ) : ℕ :=
  tablesCost W h + Grid.filterCost (2*h+2) (h*(h+3)) W G

theorem gridMask_runs (hr : Function.Injective r) {h W G : ℕ} {s : Store K}
    (hs : Start r h W G s) :
    RunsLE (gridMask r) s
      (s[r .Qc ↦ unary (2*h+2)][r .Pc ↦ unary (h*(h+3))]
        [r .Dt ↦ (Minor.pTable (2*h+2) (h*(h+3)) W (Grid.acceptZ h)).flatten]
        [r .Bt ↦ (Minor.pTable (2*h+2) (h*(h+3)) W Grid.powerZ).flatten]
        [r (.grid .Mask) ↦ Grid.maskBits W (Grid.acceptZ h) Grid.powerZ (h*(h+3)) (2*h+2) G])
      (gridMaskCost W h G) := by
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  have hg : Function.Injective fun x => r (.grid x) := fun a b e => Reg.grid.inj (hr e)
  refine ((tables_runs hr hs).seq (Grid.filter_runs hg (grid_start hr hs))).congr rfl ?_
    (by unfold gridMaskCost; exact le_rfl)
  have hM : s (r (.grid .Mask)) = [] := hs.empty _ (by decide)
  simp [ne,hM]

section Fixed
open CoMoMRecursiveEvaluator CoMoMGenericMinors
variable {V : Type} [Fintype V]

/-- For a core order `c` of length `h`, with the grid size of its term on the grid filter's
counter and a sufficient width, the flow leaves on `Mask` the membership bits of the grid
that `Exec.fixed c` interpolates on. -/
theorem gridMask_fixed (hr : Function.Injective r) (c : List V) {W G : ℕ}
    (hG : G = gridSize (types c.length) (2*c.length+2) (Fintype.card V))
    (hW : (types c.length).factorial *
      (1 + G * (2*c.length+2)^(types c.length - 1))^(types c.length) < 2^W)
    {s : Store K} (hs : Start r c.length W G s) :
    RunsLE (gridMask r) s
      (s[r .Qc ↦ unary (2*c.length+2)][r .Pc ↦ unary (c.length*(c.length+3))]
        [r .Dt ↦ (Minor.pTable (2*c.length+2) (c.length*(c.length+3)) W
          (Grid.acceptZ c.length)).flatten]
        [r .Bt ↦ (Minor.pTable (2*c.length+2) (c.length*(c.length+3)) W Grid.powerZ).flatten]
        [r (.grid .Mask) ↦ ((List.range G).map fun j : ℕ =>
          decide (((j : ℚ)+1) ∈ Exec.grid (HasseCounting.matrix (Exec.accept c))
            (integerMatrix (fun i : Slot c => i.val) (Exec.exponent (types c.length)))
            (Fintype.card V))).reverse])
      (gridMaskCost W c.length G) := by
  subst hG
  have fg := Grid.fixed_grid c hW
  rw [types_pred] at fg
  rw [← fg]
  exact gridMask_runs hr hs

end Fixed

end HasseCounting.Stack.Layout
