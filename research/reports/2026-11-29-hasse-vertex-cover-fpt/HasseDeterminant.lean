import HasseCoreOracle
import HasseTableFlow

/-! Determinants on stacks by the Leibniz expansion. A sweep over the tuples
of `m` indices below `m` keeps the tuples with distinct entries, which are
the permutations. For each of them a loop multiplies the matrix entries named
by the positions, reading them from a record table, and the product is negated
once for every inversion that the pair check counts. The sum of the signed
products is the determinant. All arithmetic is in words of one width, so the
result is the encoded determinant modulo a power of two at every width. -/
namespace HasseCounting.Stack.Det
open Odometer Arith Routines Records

/-! ### The Leibniz expansion over tuples -/

/-- A later entry below an earlier one: an inversion. -/
def below (x y : ℕ) : Bool := decide (x < y)

/-- No two entries are related. -/
def never (_ _ : ℕ) : Bool := false

/-- The violations of a tuple, counted position by position. -/
theorem violations_eq (rel : ℕ → ℕ → Bool) (acc rest : List ℕ) :
    violations rel acc rest = ∑ i ∈ Finset.range rest.length,
      ((acc.map (ind rel (rest.getD i 0))).sum +
        ∑ j ∈ Finset.range i, ind rel (rest.getD i 0) (rest.getD j 0)) := by
  induction rest generalizing acc with
  | nil => simp [violations]
  | cons x rest ih =>
    rw [violations,ih (x :: acc),List.length_cons,Finset.sum_range_succ']
    simp only [List.getD_cons_succ,List.getD_cons_zero,Finset.range_zero,Finset.sum_empty,
      add_zero,List.map_cons,List.sum_cons,Finset.sum_range_succ']
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

theorem getD_ofFn {m : ℕ} (f : Fin m → ℕ) (i : Fin m) : (List.ofFn f).getD i 0 = f i := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

/-- The violations of a tuple given by a function, as a double sum over pairs of positions. -/
theorem violations_ofFn (rel : ℕ → ℕ → Bool) {m : ℕ} (f : Fin m → ℕ) :
    violations rel [] (List.ofFn f) = ∑ q : Fin m, ∑ p ∈ Finset.Iio q, ind rel (f q) (f p) := by
  rw [violations_eq,List.length_ofFn]
  simp only [List.map_nil,List.sum_nil,zero_add]
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => ∑ j ∈ Finset.range i, ind rel ((List.ofFn f).getD i 0) ((List.ofFn f).getD j 0))]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Nat.Iio_eq_range,← Fin.map_valEmbedding_Iio,Finset.sum_map]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp

/-- The sign of a permutation is minus one to the number of inversions of its tuple. -/
theorem sign_ofFn {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = (-1) ^ violations below [] (List.ofFn fun i => (σ i : ℕ)) := by
  rw [violations_ofFn,σ.sign_eq_prod_prod_Iio,← Finset.prod_pow_eq_pow_sum,Units.coe_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [← Finset.prod_pow_eq_pow_sum,Units.coe_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpq : p < q := Finset.mem_Iio.mp hp
  have hne : (σ q : ℕ) ≠ σ p := fun e => hpq.ne (σ.injective (Fin.ext e)).symm
  have hlt : σ p < σ q ↔ ¬ (σ q : ℕ) < σ p := by
    rw [Fin.lt_def]
    omega
  by_cases h : σ p < σ q
  · have h' : ¬ (σ q : ℕ) < σ p := hlt.mp h
    simp [ind,below,hne,h,h']
  · have h' : (σ q : ℕ) < σ p := by
      by_contra c
      exact h (hlt.mpr c)
    simp [ind,below,hne,h,h']

/-- The product of `A (w i) (k+i)` over the positions `i` of a tuple. -/
def diag (A : ℕ → ℕ → ℤ) : ℕ → List ℕ → ℤ
  | _, [] => 1
  | k, d :: w => A d k * diag A (k+1) w

theorem diag_ofFn (A : ℕ → ℕ → ℤ) {m : ℕ} (f : Fin m → ℕ) (k : ℕ) :
    diag A k (List.ofFn f) = ∏ i : Fin m, A (f i) (k + i) := by
  induction m generalizing k with
  | zero => simp [diag]
  | succ m ih =>
    rw [List.ofFn_succ,diag,ih,Fin.prod_univ_succ]
    simp only [Fin.val_zero,add_zero,Fin.val_succ]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.add_assoc,Nat.add_comm 1]

/-- The signed Leibniz term of a tuple. -/
def term (A : ℕ → ℕ → ℤ) (w : List ℕ) : ℤ := (-1) ^ violations below [] w * diag A 0 w

/-- The permutation of a tuple of `m` distinct entries below `m`. -/
noncomputable def permOf {m : ℕ} (w : List ℕ) (hl : w.length = m) (hb : ∀ d ∈ w, d < m) (hn : w.Nodup) :
    Equiv.Perm (Fin m) :=
  Equiv.ofBijective (fun i => ⟨w[i.val]'(hl ▸ i.isLt),hb _ (List.getElem_mem _)⟩)
    (Finite.injective_iff_bijective.mp fun i j e =>
      Fin.ext ((List.Nodup.getElem_inj_iff hn).mp (congrArg Fin.val e)))

theorem ofFn_permOf {m : ℕ} (w : List ℕ) (hl : w.length = m) (hb : ∀ d ∈ w, d < m)
    (hn : w.Nodup) : (List.ofFn fun i => (permOf w hl hb hn i : ℕ)) = w := by
  subst hl
  exact List.ofFn_getElem

theorem pow_self_pos (m : ℕ) : 0 < m^m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · exact pow_pos h _

/-- Reindex a payload paid once per accepted tuple by its permutation.
This applies both to the integer determinant and to the natural time. -/
theorem accepted_sum {R : Type} [AddCommMonoid R] (m : ℕ) (g : List ℕ → R) :
    (∑ j ∈ Finset.range (m^m), if violations never [] (unrank m m j) = 0
      then g (unrank m m j) else 0) =
    ∑ σ : Equiv.Perm (Fin m), g (List.ofFn fun i => (σ i : ℕ)) := by
  have hb := pow_self_pos m
  have tup : ∀ σ : Equiv.Perm (Fin m),
      (∀ d ∈ List.ofFn (fun i => (σ i : ℕ)), d < m) ∧
        (List.ofFn fun i => (σ i : ℕ)).length = m := fun σ => by
    refine ⟨fun d hd => ?_,List.length_ofFn⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
    exact (σ i).isLt
  have rk (σ : Equiv.Perm (Fin m)) :
      unrank m m (rank m (List.ofFn fun i => (σ i : ℕ))) = List.ofFn fun i => (σ i : ℕ) := by
    have := unrank_rank (tup σ).1
    rwa [(tup σ).2] at this
  have nd : ∀ σ : Equiv.Perm (Fin m), (List.ofFn fun i => (σ i : ℕ)).Nodup := fun σ =>
    List.nodup_ofFn.mpr fun _ _ e => σ.injective (Fin.ext e)
  have nv : ∀ w : List ℕ, violations never [] w = 0 ↔ w.Nodup := fun w => by
    rw [violations_nil]
    simp only [never,and_true]
    exact ⟨fun h => h.imp fun e => Ne.symm e,fun h => h.imp fun e => Ne.symm e⟩
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun σ _ => rank m (List.ofFn fun i => (σ i : ℕ))) ?_ ?_ ?_ ?_
  · intro σ _
    rw [Finset.mem_filter, Finset.mem_range, rk σ, nv]
    have hr := rank_lt (tup σ).1
    rw [(tup σ).2] at hr
    exact ⟨hr, nd σ⟩
  · intro σ _ τ _ e
    have eq := (rk σ).symm.trans ((congrArg (unrank m m) e).trans (rk τ))
    ext i
    exact congrFun (List.ofFn_injective eq) i
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    have hd := unrank_lt_of_pow hb j
    have hl := length_unrank m m j
    have hn := (nv _).mp hj.2
    refine ⟨permOf _ hl hd hn, Finset.mem_univ _, ?_⟩
    rw [ofFn_permOf, rank_unrank _ _ _ hj.1]
  · intro σ _
    rw [rk σ]

/-- The Leibniz expansion as a sum over the rounds of a sweep over `m` indices below `m`:
the rounds whose tuple has distinct entries contribute their signed terms. -/
theorem det_rounds (m : ℕ) (A : ℕ → ℕ → ℤ) :
    (Matrix.of fun i j : Fin m => A i j).det =
      ∑ j ∈ Finset.range (m^m), if violations never [] (unrank m m (m^m-1-j)) = 0
        then term A (unrank m m (m^m-1-j)) else 0 := by
  rw [Matrix.det_apply', Finset.sum_range_reflect (fun j =>
    if violations never [] (unrank m m j) = 0 then term A (unrank m m j) else 0) (m^m),
    accepted_sum m (term A)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [term, diag_ofFn, ← sign_ofFn]
  simp

/-! ### Oracles -/

variable {K : Type} [DecidableEq K]

local notation:max s "[" k " ↦ " v "]" => Function.update s k v

/-- Pushing false answers `never`. -/
theorem neverOracle_exact (X Y R : K) (dm : ℕ) :
    ExactOracle (put R false) X Y R never (fun _ => True) dm (fun _ _ => 1) :=
  fun s _ _ _ _ _ _ _ => put_runs R false s

theorem neverOracle (X Y R : K) (dm : ℕ) :
    Oracle (put R false) X Y R never (fun _ => True) dm 1 :=
  fun s x y hx hy ok hX hY => (neverOracle_exact X Y R dm s x y hx hy ok hX hY).le le_rfl

theorem compare_lt (a b : ℕ) : (compare a b == .lt) = decide (a < b) := by
  rcases lt_trichotomy a b with h | h | h
  · simp [Nat.compare_eq_lt.mpr h,h]
  · simp [h]
  · simp [Nat.compare_eq_gt.mpr h,Nat.lt_asymm h]

/-- The comparison of two unary numbers answers `below`. -/
theorem belowOracle_exact {X Y X' Y' R : K} (h : [X,Y,X',Y',R].Nodup) (dm : ℕ) :
    ExactOracle (cmpFlow X Y X' Y' R (· == .lt)) X Y R below
      (Holds [(X',[]),(Y',[])]) dm (fun x y => 3*min x y+3) := by
  intro s x y _ _ hOk hX hY
  have h' := h
  nodup_ne h'
  have g : CmpRegs X Y X' Y' R := by constructor <;> assumption
  exact (cmpFlow_runs g (· == .lt) hX hY (hOk (X',[]) (by simp)) (hOk (Y',[]) (by simp))).congr
    (by simp only [compare_lt,below]) rfl

theorem belowOracle {X Y X' Y' R : K} (h : [X,Y,X',Y',R].Nodup) (dm : ℕ) :
    Oracle (cmpFlow X Y X' Y' R (· == .lt)) X Y R below
      (Holds [(X',[]),(Y',[])]) dm (3*dm+3) := by
  intro s x y hx hy hOk hX hY
  exact (belowOracle_exact h dm s x y hx hy hOk hX hY).le (by change 3 * min x y + 3 ≤ 3 * dm + 3; omega)

/-! ### The register file -/

/-- Stacks of the determinant flow: the order sweep (`D` to `Bad`), the scratch of
the comparison oracle, the counter scratch of the sign, the order and the column
base, the width scratch, the product and the accumulated sum, the record table and
the arithmetic unit. The table's input-output stack is the unit's right operand. -/
inductive Reg
  | D | E | B | T | F | P | P' | X | Y | X' | Y' | R | Bad
  | X'' | Y'' | Bad'
  | size | base | W' | prod | acc
  | tab | idx | wid | cnt | buf | tmp
  | lhs | rhs | out | factor | saved | result | quo
  deriving DecidableEq

variable (r : Reg → K)

/-- The arithmetic unit of the determinant flow. -/
def alu : Wiring K := ⟨r .lhs,r .rhs,r .out,r .factor,r .saved,r .result,r .quo⟩

/-- The record table of the determinant flow; records arrive on the right operand. -/
def tbl : Table K := ⟨r .tab,r .idx,r .wid,r .cnt,r .buf,r .tmp,r .rhs⟩

/-- The records of an `m` by `m` matrix at width `W+1`, column by column: record
`i*m+d` holds the entry in row `d` and column `i`. -/
def records (m W : ℕ) (A : ℕ → ℕ → ℤ) : List (List Bool) :=
  (List.range (m*m)).map fun a => enc (W+1) (A (a % m) (a / m))

theorem length_records (m W : ℕ) (A : ℕ → ℕ → ℤ) : (records m W A).length = m*m := by
  simp [records]

theorem records_width (m W : ℕ) (A : ℕ → ℕ → ℤ) : ∀ x ∈ records m W A, x.length = W+1 := by
  intro x hx
  obtain ⟨a,-,rfl⟩ := List.mem_map.mp hx
  exact enc_length _ _

theorem index_lt {m i d : ℕ} (hi : i < m) (hd : d < m) : i*m+d < m*m := by
  have : i*m + m ≤ m*m := by
    have := Nat.mul_le_mul_right m (show i+1 ≤ m by omega)
    rw [Nat.succ_mul] at this
    exact this
  omega

theorem records_get {m W : ℕ} {A : ℕ → ℕ → ℤ} {i d : ℕ} (hi : i < m) (hd : d < m) :
    (records m W A)[i*m+d]'(by rw [length_records]; exact index_lt hi hd) = enc (W+1) (A d i) := by
  have hm : 0 < m := by omega
  have e1 : (i*m+d) % m = d := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hd]
  have e2 : (i*m+d) / m = i := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hm,Nat.div_eq_of_lt hd,Nat.zero_add]
  simp only [records,List.getElem_map,List.getElem_range,e1,e2]

/-! ### Flows -/

/-- Multiply the product by the record of the leading entry of `D` in the current
column block, advance the block by the order and move the entry onto `P`. -/
def factorStep : Flow K :=
  .seq (peekRun (r .D) (r .idx) (r .T)) (.seq (copyAll (r .base) (r .idx) (r .T))
    (.seq (moveWord (r .prod) (r .lhs) (r .T)) (.seq (readFlow (tbl r)) (.seq (mulFlow (alu r))
      (.seq (moveWord (r .out) (r .prod) (r .T)) (.seq (copyAll (r .size) (r .base) (r .T))
        (transferRun (r .D) (r .P) (r .T))))))))

/-- Multiply the product by the entries that the tuple on `D` names, one per
column; the tuple is restored and the column base dropped. -/
def productFlow : Flow K :=
  .seq (.loop (peekCode (r .D)) (factorStep r))
    (.seq (transferAll (r .P) (r .D) (r .T)) (dropAll (r .base)))

/-- Negate the product. -/
def negStep : Flow K :=
  .seq (moveWord (r .prod) (r .lhs) (r .T)) (.seq (negFlow (alu r)) (moveWord (r .out) (r .prod) (r .T)))

/-- Count the inversions of the tuple and negate the product once for each. -/
def signFlow : Flow K :=
  .seq (pairs (r .D) (r .P) (r .P') (r .X) (r .Y) (r .T) (r .X') (r .Y') (r .R) (r .Bad)
      (cmpFlow (r .X) (r .Y) (r .X'') (r .Y'') (r .R) (· == .lt)))
    (.seq (times (r .Bad) (r .Bad') (negStep r)) (dropAll (r .Bad)))

/-- Add the product into the accumulated sum. -/
def addIn : Flow K :=
  .seq (moveWord (r .acc) (r .lhs) (r .T)) (.seq (moveWord (r .prod) (r .rhs) (r .T))
    (.seq (addFlow (alu r)) (moveWord (r .out) (r .acc) (r .T))))

/-- The signed term of a permutation tuple, added into the sum. -/
def termFlow : Flow K :=
  .seq (oneWord (r .wid) (r .W') (r .prod)) (.seq (productFlow r) (.seq (signFlow r) (addIn r)))

/-- The determinant: clear the sum, lay out the first tuple, sweep the tuples of
distinct entries with `termFlow` as the body, and drop the tuple and digit bound. -/
def detFlow : Flow K :=
  .seq (zeroWord (r .wid) (r .W') (r .acc)) (.seq (copyAll (r .size) (r .B) (r .T))
    (.seq (drop (r .B)) (.seq (Odometer.start (r .D) (r .E) (r .B) (r .T) (r .size))
      (.seq (orderSweep (r .D) (r .E) (r .B) (r .T) (r .F) (r .P) (r .P') (r .X) (r .Y) (r .X')
          (r .Y') (r .R) (r .Bad) (put (r .R) false) (termFlow r))
        (.seq (dropAll (r .D)) (dropAll (r .B)))))))

/-! ### Costs -/

/-- A bound on one factor step at order `m` and width `W+1`. -/
def stepCost (m W : ℕ) : ℕ :=
  2*m+3 + (2*(m*m)+2) + (2*(W+1)+2) + readCost (m*m) (W+1) + mulCost (W+1) + (2*(W+1)+2) +
    (2*m+2) + (2*m+3)

/-- A bound on the product of `m` entries. -/
def productCost (m W : ℕ) : ℕ := m*(stepCost m W+1)+1 + (m*(2*m+4)+1) + (m*m+1)

/-- A bound on the sign correction of a tuple of `m` entries. -/
def signCost (m W : ℕ) : ℕ :=
  (m*(5*m+12+m*(10*m+(3*m+3)+19))+1+(m*(2*m+4)+1)) + (2*m*m*(6*W+13)+2*m*m+2) + (2*m*m+1)

/-- A bound on the signed term of a permutation tuple. -/
def termCost (m W : ℕ) : ℕ := 3*W+7 + productCost m W + signCost m W + (8*W+16)

/-- A bound on the determinant of an `m` by `m` matrix at width `W+1`. -/
def detCost (m W : ℕ) : ℕ :=
  (3*(W+1)+2) + (2*m+2) + 1 + (2*m+2+(m*(2*(m-1)+4)+1)) +
    (m^m*((m*(5*m+12+m*(10*m+1+19))+1+(m*(2*m+4)+1)+(termCost m W+2+2*m*m))+
      m*(2*m+6)+5)+1) + (m*m+1) + m

theorem readCost_mono {a b : ℕ} (h : a ≤ b) (W : ℕ) : readCost a W ≤ readCost b W := by
  unfold readCost
  have h1 := Nat.mul_le_mul_right (2*W+3) h
  have h2 := Nat.mul_le_mul_right W (show a+1 ≤ b+1 by omega)
  omega

/-! ### Exact durations

Neither the signs of the matrix entries nor reduction modulo the word
width affect these charges. The digit, position and inversion count
belong to the tuple being visited. -/

/-- Read row `d` of column `i` and advance to the next column. -/
def factorTicks (m W i d : ℕ) :=
  2*d+3 + (2*(i*m)+2) + (2*(W+1)+2) + readCost (i*m+d) (W+1) + mulCost (W+1) +
    (2*(W+1)+2) + (2*m+2) + (2*d+3)

theorem factorTicks_le {m i d : ℕ} (W : ℕ) (hi : i < m) (hd : d < m) :
    factorTicks m W i d ≤ stepCost m W := by
  have h1 := readCost_mono (index_lt hi hd).le (W+1)
  have h2 := Nat.mul_le_mul_right m hi.le
  unfold factorTicks stepCost
  omega

/-- Include the final test, restoration of the tuple and clearing the column base. -/
def productTicks (m W : ℕ) (w : List ℕ) :=
  ((∑ i ∈ Finset.range m, (factorTicks m W i (w.getD i 0) + 1)) + 1) +
    (((w.reverse.map fun a => 2*a+4).sum + 1) + (m*m+1))

theorem productTicks_le {m : ℕ} (W : ℕ) {w : List ℕ}
    (hl : w.length = m) (hw : ∀ d ∈ w, d < m) :
    productTicks m W w ≤ productCost m W := by
  have steps : (∑ i ∈ Finset.range m, (factorTicks m W i (w.getD i 0) + 1)) ≤
      ∑ _i ∈ Finset.range m, (stepCost m W + 1) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h := Finset.mem_range.mp hi
    have hw' : i < w.length := by omega
    rw [List.getD_eq_getElem _ _ hw']
    exact Nat.add_le_add_right (factorTicks_le W h (hw _ (List.getElem_mem hw'))) 1
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at steps
  have back := List.sum_le_length_nsmul (w.reverse.map fun a => 2*a+4) (2*m+4) fun y hy => by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    have := hw a (List.mem_reverse.mp ha)
    omega
  simp only [List.length_map,List.length_reverse,hl,smul_eq_mul] at back
  unfold productTicks productCost
  omega

/-- The sign phase visits every pair, negates once per inversion and
drains the restored inversion counter. -/
def signTicks (W : ℕ) (w : List ℕ) :=
  let v := violations below List.nil w
  pairsTicks below (fun x y => 3*min x y+3) w + ((v*(6*W+13)+v+2) + (v+1))

def termTicks (m W : ℕ) (w : List ℕ) :=
  3*W+7 + (productTicks m W w + (signTicks W w + (8*W+16)))

/-- All tuples pay for filtering and decrement. Only those with
distinct digits pay for the signed product. The final wrap restores
the maximal tuple, with `m*m` unary cells including its separators. -/
def detTicks (m W : ℕ) :=
  (3*(W+1)+2) + (2*m+2) + 1 + (2*m+2+(m*(2*(m-1)+4)+1)) +
    orderSweepTicks m m never (fun _ _ => 1) (termTicks m W) + (m*m+1) + m

/-! ### Arithmetic of the expansion -/

theorem diag_concat (A : ℕ → ℕ → ℤ) (k : ℕ) (l : List ℕ) (d : ℕ) :
    diag A k (l ++ [d]) = diag A k l * A d (k + l.length) := by
  induction l generalizing k with
  | nil => simp [diag]
  | cons e l ih =>
    rw [List.cons_append,diag,diag,ih,List.length_cons,mul_assoc]
    congr 3
    omega

theorem violations_le (rel : ℕ → ℕ → Bool) (acc rest : List ℕ) :
    violations rel acc rest ≤ 2 * rest.length * (acc.length + rest.length) := by
  induction rest generalizing acc with
  | nil => simp [violations]
  | cons x rest ih =>
    have h1 := ih (x :: acc)
    have h2 : (acc.map (ind rel x)).sum ≤ acc.length * 2 := by
      have := List.sum_le_length_nsmul (acc.map (ind rel x)) 2 fun y hy => by
        obtain ⟨z,-,rfl⟩ := List.mem_map.mp hy
        unfold ind
        split_ifs <;> simp
      simpa using this
    rw [violations]
    simp only [List.length_cons] at h1 ⊢
    nlinarith

theorem signTicks_le {m : ℕ} (W : ℕ) {w : List ℕ}
    (hl : w.length = m) (hw : ∀ d ∈ w, d < m) :
    signTicks W w ≤ signCost m W := by
  have cmp : ∀ x y : ℕ, x < m → y < m → 3*min x y+3 ≤ 3*m+3 := by
    intro x y hx _
    omega
  have scan := pairsTicks_le below (cq := fun x y => 3*min x y+3) (b := 3*m+3) cmp w hw
  rw [hl] at scan
  have inv : violations below List.nil w ≤ 2*m*m := by
    simpa [hl] using violations_le below List.nil w
  have neg := Nat.mul_le_mul_right (6*W+13) inv
  simp only [signTicks,signCost]
  omega

theorem termTicks_le {m : ℕ} (W : ℕ) {w : List ℕ}
    (hl : w.length = m) (hw : ∀ d ∈ w, d < m) :
    termTicks m W w ≤ termCost m W := by
  have prod := productTicks_le W hl hw
  have sign := signTicks_le W hl hw
  unfold termTicks termCost
  omega

theorem detTicks_le (W : ℕ) {m : ℕ} (hm : 0 < m) : detTicks m W ≤ detCost m W := by
  have sweep := orderSweepTicks_le (rel := never) (cq := fun _ _ => 1) (cp := termTicks m W)
    (cqMax := 1) (cpMax := termCost m W) (pow_pos hm m) (fun _ _ _ _ => le_rfl)
    (fun _ hl hw => termTicks_le W hl hw)
  unfold detTicks detCost
  omega

/-- The partial sums of the Leibniz expansion over the first `j` rounds. -/
def psum (m : ℕ) (A : ℕ → ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range j, if violations never ([] : List ℕ) (unrank m m (m^m-1-i)) = 0
    then term A (unrank m m (m^m-1-i)) else 0

theorem psum_det (m : ℕ) (A : ℕ → ℕ → ℤ) :
    psum m A (m^m) = (Matrix.of fun i j : Fin m => A i j).det := (det_rounds m A).symm

theorem length_ulist_unrank {m : ℕ} (hm : 0 < m) (x : ℕ) : (ulist (unrank m m x)).length ≤ m*m := by
  rw [length_ulist,length_unrank]
  have h := List.sum_le_length_nsmul (unrank m m x) (m-1) fun d hd => by
    have := unrank_lt_of_pow (pow_pos hm m) x d hd
    omega
  rw [length_unrank,smul_eq_mul] at h
  obtain ⟨k,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
  rw [Nat.add_sub_cancel] at h
  rw [show (k+1)*(k+1) = (k+1)*k + (k+1) by ring]
  omega

/-! ### Stores of the determinant flow -/

/-- The stacks that the determinant flow keeps: the order on `size`, the width on
`wid` and the records on `tab`. The live stacks `D`, `B`, `acc`, `prod`, `P`,
`base` and `Bad` may hold anything; every other stack of `Reg` is empty. -/
structure Frame (m W : ℕ) (A : ℕ → ℕ → ℤ) (s : Store K) : Prop where
  size : s (r .size) = unary m
  wid : s (r .wid) = unary (W+1)
  tab : s (r .tab) = (records m W A).flatten
  empty : ∀ x, x ∉ [Reg.size,.wid,.tab,.D,.B,.acc,.prod,.P,.base,.Bad] → s (r x) = []

/-- The stores of the product loop after `i` factors. -/
def prodStage (s : Store K) (m W : ℕ) (A : ℕ → ℕ → ℤ) (w : List ℕ) (i : ℕ) : Store K :=
  s[r .D ↦ ulist (w.drop i)][r .P ↦ ulist (w.take i).reverse][r .base ↦ unary (i*m)]
    [r .prod ↦ enc (W+1) (diag A 0 (w.take i))]

/-- The stores of the determinant sweep after `j` rounds: the tuple of the round,
and the partial sum. -/
def detStage (s : Store K) (m W : ℕ) (A : ℕ → ℕ → ℤ) (j : ℕ) : Store K :=
  s[r .acc ↦ enc (W+1) (psum m A j)][r .B ↦ unary (m-1)]
    [r .D ↦ ulist (if j < m^m then unrank m m (m^m-1-j) else unrank m m (m^m-1))]

variable {r}

omit [DecidableEq K] in
theorem nodup_regs (hr : Function.Injective r) {l : List Reg} (h : l.Nodup) : (l.map r).Nodup :=
  h.map hr

theorem Frame.update (hr : Function.Injective r) {m W : ℕ} {A : ℕ → ℕ → ℤ} {s : Store K}
    (hs : Frame r m W A s) {x : Reg} (hx : x ∈ [Reg.D,.B,.acc,.prod,.P,.base,.Bad])
    (v : List Bool) : Frame r m W A (s[r x ↦ v]) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have h1 : Reg.size ≠ x := by rintro rfl; simp at hx
  have h2 : Reg.wid ≠ x := by rintro rfl; simp at hx
  have h3 : Reg.tab ≠ x := by rintro rfl; simp at hx
  refine ⟨by simp [hr',h1,hs.size],by simp [hr',h2,hs.wid],by simp [hr',h3,hs.tab],
    fun y hy => ?_⟩
  have : y ≠ x := by
    rintro rfl
    exact hy (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
  simp [hr',this,hs.empty y hy]

theorem peekCode_cons {A : K} {s : Store K} {d : ℕ} {l : List ℕ} (hA : s A = ulist (d :: l)) :
    execute (peekCode A) s = (some true,s) := by
  cases d with
  | zero => simp [peekCode,execute,hA]
  | succ a => simp [peekCode,execute,hA,unary_succ]

theorem peekCode_nil {A : K} {s : Store K} (hA : s A = []) :
    execute (peekCode A) s = (some false,s) := by
  simp [peekCode,execute,hA]

theorem negFlow_avoids (u : Wiring K) {Z : K} (hZ : Z ∉ u.list) : (negFlow u).Avoids Z :=
  Flow.avoids_call (u.map_ne hZ) _ fun _ => trivial

/-! ### Runs -/

theorem factorStep_runs (hr : Function.Injective r) {m W : ℕ} {A : ℕ → ℕ → ℤ} {s : Store K}
    (hs : Frame r m W A s) {d i : ℕ} {rest : List ℕ} {x : ℤ} (hd : d < m) (hi : i < m)
    (hD : s (r .D) = ulist (d :: rest)) (hb : s (r .base) = unary (i*m))
    (hp : s (r .prod) = enc (W+1) x) :
    Runs (factorStep r) s
      (s[r .D ↦ ulist rest][r .P ↦ unary d ++ false :: s (r .P)][r .base ↦ unary ((i+1)*m)]
        [r .prod ↦ enc (W+1) (x * A d i)])
      (factorTicks m W i d) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  have z := hs.empty
  have c1 : Runs (peekRun (r .D) (r .idx) (r .T)) s (s[r .idx ↦ unary d]) (2*d+3) := by
    refine (peekRun_runs (ne (by decide)) (ne (by decide)) (ne (by decide)) (r := ulist rest)
      (by simpa using hD) (z .T (by decide))).congr ?_ rfl
    rw [z .idx (by decide),List.append_nil]
  have c2 : Runs (copyAll (r .base) (r .idx) (r .T)) (s[r .idx ↦ unary d])
      (s[r .idx ↦ unary (i*m+d)]) (2*(i*m)+2) := by
    refine (copyAll_runs (ne (by decide)) (ne (by decide)) (ne (by decide))
      (by simp [hr',z .T (by decide)])).congr ?_ ?_
    · simp [hr',hb,unary_add]
    · simp [hr',hb]
  have c3 : Runs (moveWord (r .prod) (r .lhs) (r .T)) (s[r .idx ↦ unary (i*m+d)])
      (s[r .idx ↦ unary (i*m+d)][r .prod ↦ []][r .lhs ↦ enc (W+1) x]) (2*(W+1)+2) := by
    refine (moveWord_runs (nodup_regs hr (l := [.prod,.lhs,.T]) (by decide)) (enc (W+1) x)
      (by simp [hr',hp]) (by simp [hr',z .T (by decide)])).congr ?_ (by simp [enc_length])
    simp [hr',z .lhs (by decide)]
  have c4 : Runs (readFlow (tbl r)) (s[r .idx ↦ unary (i*m+d)][r .prod ↦ []][r .lhs ↦ enc (W+1) x])
      (s[r .prod ↦ []][r .lhs ↦ enc (W+1) x][r .rhs ↦ enc (W+1) (A d i)])
      (readCost (i*m+d) (W+1)) := by
    refine (readFlow_runs (tbl r)
      (nodup_regs hr (l := [.tab,.idx,.wid,.cnt,.buf,.tmp,.rhs]) (by decide)) (W+1)
      (records m W A) (records_width m W A) (i*m+d)
      (by rw [length_records]; exact index_lt hi hd) (by simp [tbl,hr',hs.tab])
      (by simp [tbl,hr']) (by simp [tbl,hr',hs.wid]) (by simp [tbl,hr',z .cnt (by decide)])
      (by simp [tbl,hr',z .buf (by decide)]) (by simp [tbl,hr',z .tmp (by decide)])).congr ?_ rfl
    rw [records_get hi hd]
    have zi := z .idx (by decide)
    have zr := z .rhs (by decide)
    funext k
    simp only [tbl]
    chain_at k [r .idx,r .prod,r .lhs,r .rhs]
  have c5 : Runs (mulFlow (alu r)) (s[r .prod ↦ []][r .lhs ↦ enc (W+1) x][r .rhs ↦ enc (W+1) (A d i)])
      (s[r .prod ↦ []][r .out ↦ enc (W+1) (x * A d i)]) (mulCost (W+1)) := by
    refine (mulFlow_runs (alu r)
      (nodup_regs hr (l := [.lhs,.rhs,.out,.factor,.saved,.result,.quo]) (by decide)) (W+1) x (A d i)
      (by simp [alu,hr']) (by simp [alu]) (by simp [alu,hr',z .out (by decide)])
      (by simp [alu,hr',z .factor (by decide)]) (by simp [alu,hr',z .saved (by decide)])
      (by simp [alu,hr',z .result (by decide)]) (by simp [alu,hr',z .quo (by decide)])).congr ?_ rfl
    have zl := z .lhs (by decide)
    have zr := z .rhs (by decide)
    funext k
    simp only [alu]
    chain_at k [r .prod,r .lhs,r .rhs,r .out]
  have c6 : Runs (moveWord (r .out) (r .prod) (r .T))
      (s[r .prod ↦ []][r .out ↦ enc (W+1) (x * A d i)])
      (s[r .prod ↦ enc (W+1) (x * A d i)]) (2*(W+1)+2) := by
    refine (moveWord_runs (nodup_regs hr (l := [.out,.prod,.T]) (by decide)) (enc (W+1) (x * A d i))
      (by simp) (by simp [hr',z .T (by decide)])).congr ?_ (by simp [enc_length])
    have zo := z .out (by decide)
    funext k
    chain_at k [r .prod,r .out]
  have c7 : Runs (copyAll (r .size) (r .base) (r .T)) (s[r .prod ↦ enc (W+1) (x * A d i)])
      (s[r .prod ↦ enc (W+1) (x * A d i)][r .base ↦ unary ((i+1)*m)]) (2*m+2) := by
    refine (copyAll_runs (ne (by decide)) (ne (by decide)) (ne (by decide))
      (by simp [hr',z .T (by decide)])).congr ?_ (by simp [hr',hs.size])
    rw [show (i+1)*m = m + i*m by ring,unary_add]
    simp [hr',hs.size,hb]
  have c8 : Runs (transferRun (r .D) (r .P) (r .T))
      (s[r .prod ↦ enc (W+1) (x * A d i)][r .base ↦ unary ((i+1)*m)])
      ((s[r .prod ↦ enc (W+1) (x * A d i)][r .base ↦ unary ((i+1)*m)])[r .D ↦ ulist rest]
        [r .P ↦ unary d ++ false :: s (r .P)]) (2*d+3) := by
    refine (transferRun_runs (ne (by decide)) (ne (by decide)) (ne (by decide)) (r := ulist rest)
      (by simpa [hr'] using hD) (by simp [hr',z .T (by decide)])).congr ?_ rfl
    simp [hr']
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq c8))))))).congr ?_
    (by simp only [factorTicks,Nat.add_assoc])
  funext k
  chain_at k [r .D,r .P,r .base,r .prod]

theorem productFlow_exact (hr : Function.Injective r) {m W : ℕ} {A : ℕ → ℕ → ℤ} {s : Store K}
    (hs : Frame r m W A s) {w : List ℕ} (hl : w.length = m) (hw : ∀ d ∈ w, d < m)
    (hD : s (r .D) = ulist w) (hP : s (r .P) = []) (hb : s (r .base) = [])
    (hp : s (r .prod) = enc (W+1) 1) :
    Runs (productFlow r) s (s[r .prod ↦ enc (W+1) (diag A 0 w)]) (productTicks m W w) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  have hS : ∀ i, Frame r m W A (prodStage r s m W A w i) := fun i =>
    (((hs.update hr (by decide) _).update hr (by decide) _).update hr (by decide) _).update hr
      (by decide) _
  have hDi : ∀ i (hi : i < m), prodStage r s m W A w i (r .D) =
      ulist (w[i]'(by omega) :: w.drop (i+1)) := fun i hi => by
    rw [← List.drop_eq_getElem_cons]
    simp [prodStage,hr']
  have h0 : prodStage r s m W A w 0 = s := by
    have e : diag A 0 ([] : List ℕ) = 1 := rfl
    funext k
    simp only [prodStage,List.drop_zero,List.take_zero,List.reverse_nil,Nat.zero_mul,e]
    chain_at k [r .D,r .P,r .base,r .prod]
  have loop := Runs.loop_of (c := peekCode (r .D)) (p := factorStep r) m
    (prodStage r s m W A w) (prodStage r s m W A w) (fun i => factorTicks m W i (w.getD i 0))
    (fun i hi => peekCode_cons (hDi i hi))
    (fun i hi => by
      have hd := hw _ (List.getElem_mem (show i < w.length by omega))
      have f := factorStep_runs hr (hS i) (x := diag A 0 (w.take i)) hd hi (hDi i hi)
        (by simp [prodStage,hr']) (by simp [prodStage])
      refine f.congr ?_ ?_
      · have e1 : ulist (w.take (i+1)).reverse =
            unary (w[i]'(by omega)) ++ false :: ulist (w.take i).reverse := by
          have := List.take_succ_eq_append_getElem (l := w) (i := i) (by omega)
          rw [this,List.reverse_append]
          rfl
        have e2 : diag A 0 (w.take (i+1)) = diag A 0 (w.take i) * A (w[i]'(by omega)) i := by
          have := List.take_succ_eq_append_getElem (l := w) (i := i) (by omega)
          rw [this,diag_concat]
          simp only [List.length_take,Nat.zero_add]
          rw [Nat.min_eq_left (by omega)]
        funext k
        simp only [prodStage,e1,e2]
        chain_at k [r .D,r .P,r .base,r .prod]
      · rw [List.getD_eq_getElem _ _ (by omega : i < w.length)])
    (peekCode_nil (by simp [prodStage,hr',← hl]))
  rw [h0] at loop
  have ht : w.take m = w := by rw [← hl]; exact List.take_length
  have hdr : w.drop m = [] := by rw [← hl]; exact List.drop_length
  have c2 := transferAll_runs (A := r .P) (B := r .D) (T := r .T) (ne (by decide)) (ne (by decide))
    (ne (by decide)) w.reverse (s := prodStage r s m W A w m) (by simp [prodStage,hr',ht])
    (by simp [prodStage,hr',(hs.empty .T (by decide))])
  have c3 := dropAll_eq (A := r .base) (unary (m*m))
    (s := (prodStage r s m W A w m)[r .P ↦ []][r .D ↦ ulist w.reverse.reverse ++
      prodStage r s m W A w m (r .D)]) (by simp [prodStage,hr'])
  refine (loop.seq (c2.seq c3)).congr ?_ ?_
  · funext k
    simp only [prodStage,ht,hdr,List.reverse_reverse]
    chain_at k [r .D,r .P,r .base,r .prod]
  · rw [length_unary,productTicks]

theorem productFlow_runs (hr : Function.Injective r) {m W : ℕ} {A : ℕ → ℕ → ℤ} {s : Store K}
    (hs : Frame r m W A s) {w : List ℕ} (hl : w.length = m) (hw : ∀ d ∈ w, d < m)
    (hD : s (r .D) = ulist w) (hP : s (r .P) = []) (hb : s (r .base) = [])
    (hp : s (r .prod) = enc (W+1) 1) :
    RunsLE (productFlow r) s (s[r .prod ↦ enc (W+1) (diag A 0 w)]) (productCost m W) :=
  (productFlow_exact hr hs hl hw hD hP hb hp).le (productTicks_le W hl hw)

theorem negStep_runs (hr : Function.Injective r) {m W : ℕ} {A : ℕ → ℕ → ℤ} {s : Store K}
    (hs : Frame r m W A s) {y : ℤ} (hp : s (r .prod) = enc (W+1) y) :
    Runs (negStep r) s (s[r .prod ↦ enc (W+1) (-y)]) (6*W+12) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have z := hs.empty
  have c1 : Runs (moveWord (r .prod) (r .lhs) (r .T)) s
      (s[r .prod ↦ []][r .lhs ↦ enc (W+1) y]) (2*(W+1)+2) := by
    refine (moveWord_runs (nodup_regs hr (l := [.prod,.lhs,.T]) (by decide)) (enc (W+1) y)
      hp (z .T (by decide))).congr ?_ (by simp [enc_length])
    rw [z .lhs (by decide),List.append_nil]
  have c2 : Runs (negFlow (alu r)) (s[r .prod ↦ []][r .lhs ↦ enc (W+1) y])
      (s[r .prod ↦ []][r .out ↦ enc (W+1) (-y)]) (2*(W+1)+2) := by
    refine (negFlow_runs (alu r)
      (nodup_regs hr (l := [.lhs,.rhs,.out,.factor,.saved,.result,.quo]) (by decide)) (W+1) y
      (by simp [alu]) (by simp [alu,hr',z .out (by decide)])
      (by simp [alu,hr',z .saved (by decide)])).congr ?_ rfl
    have zl := z .lhs (by decide)
    funext k
    simp only [alu]
    chain_at k [r .prod,r .lhs,r .out]
  have c3 : Runs (moveWord (r .out) (r .prod) (r .T)) (s[r .prod ↦ []][r .out ↦ enc (W+1) (-y)])
      (s[r .prod ↦ enc (W+1) (-y)]) (2*(W+1)+2) := by
    refine (moveWord_runs (nodup_regs hr (l := [.out,.prod,.T]) (by decide)) (enc (W+1) (-y))
      (by simp) (by simp [hr',z .T (by decide)])).congr ?_ (by simp [enc_length])
    have zo := z .out (by decide)
    funext k
    chain_at k [r .prod,r .out]
  exact (c1.seq (c2.seq c3)).congr rfl (by omega)

theorem negStep_avoids (hr : Function.Injective r) {x : Reg}
    (hx : x ∉ [Reg.prod,.lhs,.T,.rhs,.out,.factor,.saved,.result,.quo]) :
    (negStep r).Avoids (r x) := by
  have ne : ∀ {a : Reg}, a ∈ [Reg.prod,.lhs,.T,.rhs,.out,.factor,.saved,.result,.quo] → r a ≠ r x :=
    fun ha e => hx (hr e ▸ ha)
  refine ⟨moveWord_avoids (ne (by simp)) (ne (by simp)) (ne (by simp)),
    negFlow_avoids _ ?_,moveWord_avoids (ne (by simp)) (ne (by simp)) (ne (by simp))⟩
  simp only [alu,Wiring.list,List.mem_cons,List.not_mem_nil,or_false,not_or]
  exact ⟨(ne (by simp)).symm,(ne (by simp)).symm,(ne (by simp)).symm,(ne (by simp)).symm,
    (ne (by simp)).symm,(ne (by simp)).symm,(ne (by simp)).symm⟩

theorem signFlow_exact (hr : Function.Injective r) {m W : ℕ} {A : ℕ → ℕ → ℤ} {s : Store K}
    (hs : Frame r m W A s) {w : List ℕ} (hw : ∀ d ∈ w, d < m)
    (hD : s (r .D) = ulist w) (hP : s (r .P) = []) (hB : s (r .Bad) = []) {y : ℤ}
    (hp : s (r .prod) = enc (W+1) y) :
    Runs (signFlow r) s
      (s[r .prod ↦ enc (W+1) ((-1) ^ violations below ([] : List ℕ) w * y)]) (signTicks W w) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  have z := hs.empty
  obtain ⟨v,hv⟩ : ∃ v, violations below ([] : List ℕ) w = v := ⟨_,rfl⟩
  simp only [signTicks,hv]
  have hQ := belowOracle_exact (X := r .X) (Y := r .Y) (X' := r .X'') (Y' := r .Y'') (R := r .R)
    (nodup_regs hr (l := [.X,.Y,.X'',.Y'',.R]) (by decide)) m
  have hS : Steady [r .D,r .P,r .P',r .X,r .Y,r .T,r .X',r .Y',r .R,r .Bad]
      (Holds [(r .X'',[]),(r .Y'',[])]) :=
    steady_holds fun e he => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl <;> simp [hr']
  have c1 := pairs_exact (nodup_regs hr (l := [.D,.P,.P',.X,.Y,.T,.X',.Y',.R,.Bad]) (by decide))
    hQ hS w hw hD hP (z .P' (by decide)) (z .X (by decide)) (z .Y (by decide)) (z .T (by decide))
    (z .X' (by decide)) (z .Y' (by decide)) (by
      intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl
      · exact z .X'' (by decide)
      · exact z .Y'' (by decide))
  rw [hB,List.append_nil,hv] at c1
  let S : ℕ → Store K := fun j => s[r .prod ↦ enc (W+1) ((-1) ^ j * y)]
  have c2 := times_runs (I := r .Bad) (I' := r .Bad') (ne (by decide))
    (negStep_avoids hr (by decide)) (negStep_avoids hr (by decide)) v S (fun _ => 6*W+12)
    fun j _ => by
      refine (negStep_runs hr (hs.update hr (by decide) _) (y := (-1) ^ j * y)
        (by simp)).congr ?_ rfl
      simp only [S,Function.update_idem,pow_succ]
      congr 2
      ring
  have e0 : (S 0)[r .Bad ↦ unary v][r .Bad' ↦ []] = s[r .Bad ↦ unary v] := by
    have zb := z .Bad' (by decide)
    funext k
    simp only [S,pow_zero,one_mul]
    chain_at k [r .prod,r .Bad,r .Bad']
  rw [e0,Finset.sum_const,Finset.card_range,smul_eq_mul] at c2
  have c3 := dropAll_eq (A := r .Bad) (unary v)
    (s := (S v)[r .Bad ↦ unary v][r .Bad' ↦ []]) (by simp [hr'])
  refine (c1.seq (c2.seq c3)).congr ?_ ?_
  · have zb := z .Bad' (by decide)
    funext k
    simp only [S]
    chain_at k [r .prod,r .Bad,r .Bad']
  · have iter : v*(6*W+12+1) = v*(6*W+13) := by ring
    rw [length_unary,iter]
    omega

theorem signFlow_runs (hr : Function.Injective r) {m W : ℕ} {A : ℕ → ℕ → ℤ} {s : Store K}
    (hs : Frame r m W A s) {w : List ℕ} (hl : w.length = m) (hw : ∀ d ∈ w, d < m)
    (hD : s (r .D) = ulist w) (hP : s (r .P) = []) (hB : s (r .Bad) = []) {y : ℤ}
    (hp : s (r .prod) = enc (W+1) y) :
    RunsLE (signFlow r) s
      (s[r .prod ↦ enc (W+1) ((-1) ^ violations below ([] : List ℕ) w * y)]) (signCost m W) :=
  (signFlow_exact hr hs hw hD hP hB hp).le (signTicks_le W hl hw)

theorem addIn_runs (hr : Function.Injective r) {m W : ℕ} {A : ℕ → ℕ → ℤ} {s : Store K}
    (hs : Frame r m W A s) {a b : ℤ} (ha : s (r .acc) = enc (W+1) a)
    (hb : s (r .prod) = enc (W+1) b) :
    Runs (addIn r) s (s[r .acc ↦ enc (W+1) (a+b)][r .prod ↦ []]) (8*W+16) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have z := hs.empty
  have c1 : Runs (moveWord (r .acc) (r .lhs) (r .T)) s
      (s[r .acc ↦ []][r .lhs ↦ enc (W+1) a]) (2*(W+1)+2) := by
    refine (moveWord_runs (nodup_regs hr (l := [.acc,.lhs,.T]) (by decide)) (enc (W+1) a)
      ha (z .T (by decide))).congr ?_ (by simp [enc_length])
    rw [z .lhs (by decide),List.append_nil]
  have c2 : Runs (moveWord (r .prod) (r .rhs) (r .T)) (s[r .acc ↦ []][r .lhs ↦ enc (W+1) a])
      (s[r .acc ↦ []][r .lhs ↦ enc (W+1) a][r .prod ↦ []][r .rhs ↦ enc (W+1) b]) (2*(W+1)+2) := by
    refine (moveWord_runs (nodup_regs hr (l := [.prod,.rhs,.T]) (by decide)) (enc (W+1) b)
      (by simp [hr',hb]) (by simp [hr',z .T (by decide)])).congr ?_ (by simp [enc_length])
    simp [hr',z .rhs (by decide)]
  have c3 : Runs (addFlow (alu r))
      (s[r .acc ↦ []][r .lhs ↦ enc (W+1) a][r .prod ↦ []][r .rhs ↦ enc (W+1) b])
      (s[r .acc ↦ []][r .prod ↦ []][r .out ↦ enc (W+1) (a+b)]) (2*(W+1)+2) := by
    refine (addFlow_runs (alu r)
      (nodup_regs hr (l := [.lhs,.rhs,.out,.factor,.saved,.result,.quo]) (by decide)) (W+1) a b
      (by simp [alu,hr']) (by simp [alu]) (by simp [alu,hr',z .out (by decide)])
      (by simp [alu,hr',z .saved (by decide)])).congr ?_ rfl
    have zl := z .lhs (by decide)
    have zr := z .rhs (by decide)
    funext k
    simp only [alu]
    chain_at k [r .acc,r .prod,r .lhs,r .rhs,r .out]
  have c4 : Runs (moveWord (r .out) (r .acc) (r .T))
      (s[r .acc ↦ []][r .prod ↦ []][r .out ↦ enc (W+1) (a+b)])
      (s[r .acc ↦ enc (W+1) (a+b)][r .prod ↦ []]) (2*(W+1)+2) := by
    refine (moveWord_runs (nodup_regs hr (l := [.out,.acc,.T]) (by decide)) (enc (W+1) (a+b))
      (by simp) (by simp [hr',z .T (by decide)])).congr ?_ (by simp [enc_length])
    have zo := z .out (by decide)
    funext k
    chain_at k [r .acc,r .prod,r .out]
  exact (c1.seq (c2.seq (c3.seq c4))).congr rfl (by omega)

theorem termFlow_exact (hr : Function.Injective r) {m W : ℕ} {A : ℕ → ℕ → ℤ} {s : Store K}
    (hs : Frame r m W A s) {w : List ℕ} (hl : w.length = m) (hw : ∀ d ∈ w, d < m)
    (hD : s (r .D) = ulist w) (hP : s (r .P) = []) (hb : s (r .base) = [])
    (hB : s (r .Bad) = []) (hp : s (r .prod) = []) {a : ℤ} (ha : s (r .acc) = enc (W+1) a) :
    Runs (termFlow r) s (s[r .acc ↦ enc (W+1) (a + term A w)]) (termTicks m W w) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have c1 := oneWord_runs (W := r .wid) (W' := r .W') (A := r .prod)
    (nodup_regs hr (l := [.wid,.W',.prod]) (by decide)) W hs.wid (hs.empty .W' (by decide)) hp
  have h1 := hs.update hr (x := .prod) (by decide) (enc (W+1) 1)
  have c2 := productFlow_exact hr h1 hl hw (by simp [hr',hD]) (by simp [hr',hP]) (by simp [hr',hb])
    (by simp)
  rw [Function.update_idem] at c2
  have h2 := hs.update hr (x := .prod) (by decide) (enc (W+1) (diag A 0 w))
  have c3 := signFlow_exact hr h2 hw (by simp [hr',hD]) (by simp [hr',hP]) (by simp [hr',hB])
    (y := diag A 0 w) (by simp)
  rw [Function.update_idem] at c3
  have h3 := hs.update hr (x := .prod) (by decide)
    (enc (W+1) ((-1) ^ violations below ([] : List ℕ) w * diag A 0 w))
  have c4 := addIn_runs hr h3 (a := a) (b := (-1) ^ violations below ([] : List ℕ) w * diag A 0 w)
    (by simp [hr',ha]) (by simp)
  refine (c1.seq (c2.seq (c3.seq c4))).congr ?_ rfl
  have e : term A w = (-1) ^ violations below ([] : List ℕ) w * diag A 0 w := rfl
  rw [e]
  funext k
  chain_at k [r .acc,r .prod]

theorem termFlow_runs (hr : Function.Injective r) {m W : ℕ} {A : ℕ → ℕ → ℤ} {s : Store K}
    (hs : Frame r m W A s) {w : List ℕ} (hl : w.length = m) (hw : ∀ d ∈ w, d < m)
    (hD : s (r .D) = ulist w) (hP : s (r .P) = []) (hb : s (r .base) = [])
    (hB : s (r .Bad) = []) (hp : s (r .prod) = []) {a : ℤ} (ha : s (r .acc) = enc (W+1) a) :
    RunsLE (termFlow r) s (s[r .acc ↦ enc (W+1) (a + term A w)]) (termCost m W) :=
  (termFlow_exact hr hs hl hw hD hP hb hB hp ha).le (termTicks_le W hl hw)

theorem detFlow_exact (hr : Function.Injective r) {m W : ℕ} (hm : 0 < m) {A : ℕ → ℕ → ℤ}
    {s : Store K} (hs : Frame r m W A s)
    (h0 : ∀ x ∈ [Reg.D,.B,.acc,.prod,.P,.base,.Bad], s (r x) = []) :
    Runs (detFlow r) s (s[r .acc ↦ enc (W+1) (Matrix.of fun i j : Fin m => A i j).det])
      (detTicks m W) := by
  have hr' : ∀ a b, r a = r b ↔ a = b := fun a b => hr.eq_iff
  have ne : ∀ {a b : Reg}, a ≠ b → r a ≠ r b := fun h e => h (hr e)
  have z := hs.empty
  have zD := h0 .D (by simp)
  have zB := h0 .B (by simp)
  have zA := h0 .acc (by simp)
  have hpow : 0 < m^m := pow_pos hm m
  have c1 : Runs (zeroWord (r .wid) (r .W') (r .acc)) s (s[r .acc ↦ enc (W+1) 0])
      (3*(W+1)+2) := by
    refine (zeroWord_runs (nodup_regs hr (l := [.wid,.W',.acc]) (by decide)) (W+1) hs.wid
      (z .W' (by decide))).congr ?_ rfl
    rw [zA,List.append_nil,enc_zero]
  have c2 : Runs (copyAll (r .size) (r .B) (r .T)) (s[r .acc ↦ enc (W+1) 0])
      (s[r .acc ↦ enc (W+1) 0][r .B ↦ unary m]) (2*m+2) := by
    refine (copyAll_runs (ne (by decide)) (ne (by decide)) (ne (by decide))
      (by simp [hr',z .T (by decide)])).congr ?_ (by simp [hr',hs.size])
    simp [hr',hs.size,zB]
  have c3 : Runs (drop (r .B)) (s[r .acc ↦ enc (W+1) 0][r .B ↦ unary m])
      (s[r .acc ↦ enc (W+1) 0][r .B ↦ unary (m-1)]) 1 := by
    refine (drop_runs (r .B) _).congr ?_ rfl
    simp [unary]
  have c4 : Runs (Odometer.start (r .D) (r .E) (r .B) (r .T) (r .size))
      (s[r .acc ↦ enc (W+1) 0][r .B ↦ unary (m-1)]) (detStage r s m W A 0)
      (2*m+2+(m*(2*(m-1)+4)+1)) := by
    refine (start_runs ⟨ne (by decide),ne (by decide),ne (by decide),ne (by decide),
      ne (by decide),ne (by decide),ne (by decide),ne (by decide),ne (by decide),ne (by decide)⟩
      (F := r .F) (ne (by decide)) (ne (by decide)) hm m (by simp [hr',hs.size])
      (by simp [hr',z .E (by decide)]) (by simp) (by simp [hr',z .T (by decide)])).congr ?_ rfl
    have e : psum m A 0 = 0 := by simp [psum]
    simp only [detStage,e,hpow,ite_true,Nat.sub_zero]
    simp [hr',zD]
  have hG : ∀ j, Frame r m W A (detStage r s m W A j) := fun j =>
    ((hs.update hr (by decide) _).update hr (by decide) _).update hr (by decide) _
  have hGD : ∀ j < m^m, detStage r s m W A j (r .D) = ulist (unrank m m (m^m-1-j)) :=
    fun j hj => by simp [detStage,hj]
  have zG : ∀ j, ∀ x ∈ [Reg.prod,.P,.base,.Bad], detStage r s m W A j (r x) = [] := by
    intro j x hx
    have hx' : x ≠ .D ∧ x ≠ .B ∧ x ≠ .acc := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> decide
    simp [detStage,hr',hx'.1,hx'.2.1,hx'.2.2,h0 x (by simp at hx ⊢; tauto)]
  have ezG : ∀ j, ∀ x, x ∉ [Reg.size,.wid,.tab,.D,.B,.acc,.prod,.P,.base,.Bad] →
      detStage r s m W A j (r x) = [] := fun j x hx => (hG j).empty x hx
  have c5 := orderSweep_exact (nodup_regs hr (l := [.D,.E,.B,.T,.F,.P,.P',.X,.Y,.X',.Y',.R,.Bad])
      (by decide)) hpow (neverOracle_exact (r .X) (r .Y) (r .R) m) (fun _ _ _ _ _ => trivial)
    (detStage r s m W A) hGD (by simp [detStage]) (fun j _ => ezG j .E (by decide))
    (fun j _ => by simp [detStage,hr']) (fun j _ => ezG j .T (by decide))
    (fun j _ => ezG j .F (by decide)) (fun j _ => zG j .P (by simp))
    (fun j _ => ezG j .P' (by decide)) (fun j _ => ezG j .X (by decide))
    (fun j _ => ezG j .Y (by decide)) (fun j _ => ezG j .X' (by decide))
    (fun j _ => ezG j .Y' (by decide)) (fun j _ => zG j .Bad (by simp)) (fun _ _ => trivial)
    (cp := termTicks m W)
    (fun j hj hv => by
      have t := termFlow_exact hr (hG j) (w := unrank m m (m^m-1-j)) (length_unrank _ _ _)
        (unrank_lt_of_pow hpow _) (hGD j hj) (zG j .P (by simp)) (zG j .base (by simp))
        (zG j .Bad (by simp)) (zG j .prod (by simp)) (a := psum m A j) (by simp [detStage,hr'])
      refine t.congr ?_ rfl
      have e : psum m A (j+1) = psum m A j + term A (unrank m m (m^m-1-j)) := by
        rw [psum,Finset.sum_range_succ,ite_eq_left hv]
        rfl
      funext k
      simp only [detStage,e]
      chain_at k [r .acc,r .B,r .D])
    (fun j hj hv => by
      have e : psum m A (j+1) = psum m A j := by
        rw [psum,Finset.sum_range_succ,ite_eq_right hv,add_zero]
        rfl
      funext k
      simp only [detStage,e]
      chain_at k [r .acc,r .B,r .D])
  have hN : detStage r s m W A (m^m) (r .D) = ulist (unrank m m (m^m-1)) := by
    simp [detStage]
  have c6 := dropAll_eq (A := r .D) (ulist (unrank m m (m^m-1))) hN
  have c7 := dropAll_eq (A := r .B) (unary (m-1))
    (s := (detStage r s m W A (m^m))[r .D ↦ []]) (by simp [detStage,hr'])
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq c7)))))).congr ?_ ?_
  · rw [← psum_det]
    funext k
    simp only [detStage]
    chain_at k [r .acc,r .B,r .D]
  · have drain : (ulist (unrank m m (m^m-1))).length = m*m := by
      rw [unrank_last hm,length_ulist,List.sum_replicate,List.length_replicate,smul_eq_mul,
        ← Nat.mul_succ,show (m-1).succ = m by omega]
    rw [drain,length_unary,detTicks]
    omega

theorem detFlow_runs (hr : Function.Injective r) {m W : ℕ} (hm : 0 < m) {A : ℕ → ℕ → ℤ}
    {s : Store K} (hs : Frame r m W A s)
    (h0 : ∀ x ∈ [Reg.D,.B,.acc,.prod,.P,.base,.Bad], s (r x) = []) :
    RunsLE (detFlow r) s (s[r .acc ↦ enc (W+1) (Matrix.of fun i j : Fin m => A i j).det])
      (detCost m W) :=
  (detFlow_exact hr hm hs h0).le (detTicks_le W hm)

end HasseCounting.Stack.Det
