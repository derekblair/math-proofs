import Mathproofs.Combinatorics.TernaryProductHistogram
import Mathproofs.Combinatorics.TernaryTwoCentreCheck

/-!
# Kernel-checkable certificates for the volume, separate and product tests

`TernaryProfileBlocked` and `TernaryProductHistogram` give three ways to block a profile of
the first three centres: the volume test, the separate test (further balls one at a time)
and the product test. This file turns them into Boolean checks for `decide +kernel`.

* **Shapes.** A shape (`Shape`) lists block histograms `ms` in the order of the packed
  computation, and bounds on the tails `T0, T0 + 1, …` of the product of their agreement
  distributions, whatever the block centres (`ShapeBound`). `ShapeSound` adds that the
  bounds sum to less than the number of product words. `shapeSound_of_banks` proves both
  from a bank for every histogram (`BlockDist.BankFor`) and one run of `PackedConv.shapeOK`.
* **Profiles.** A certificate (`Cert`) names the test for one profile. A product certificate
  is a shape index and the column type `σ[i]` that carries block `i` of the shape; `fitOK`
  checks that the shape fits the profile and `fitOK_sound` turns it into `Blocked`.
  `certOK` checks any certificate against an environment `Env` (the dimension, the length of
  the burning sequence, the packing width, the capacities, the shape table and a list of
  assumed profiles), and `certOK_sound` turns it into `Blocked` when the environment is sound
  (`EnvSound`) and the assumed profiles are blocked. An assumed certificate only points into
  that list: its profile is not tested, its blocking is a hypothesis of the criterion.
* **Shards.** `leavesOK`, `cellsOK` and `rowsOK` check runs of profiles, cells and rows,
  each with its certificates. `LeavesUpTo`, `CellsUpTo`, `RowsUpTo` and `AllRows` collect
  the shards; they only record that the Boolean checks pass, so certificate modules do not
  depend on the shape proofs. `no_cover_of_certs` is the final criterion; its hypothesis on
  the assumed profiles is vacuous when there are none.

Nothing here is specific to a dimension.
-/

namespace ProductCheck
open TernaryCover HammingCover TernaryContingency TernaryNumericRows PackedConv BlockDist
open BlockProduct ProductHist TwoCentre PackedBox

/-! ## Shapes -/

/-- Symbol total of a histogram. -/
def size (m : ColorCounts) : Nat := m.1 + m.2.1 + m.2.2

/-- The number of block words with symbol counts `m`. -/
def tau (m : ColorCounts) : Nat := TernaryMultinomial.multinomial (size m) m.1 m.2.1 m.2.2

/-- Block histograms in the order of the packed computation, and tail bounds. -/
structure Shape where
  ms : List ColorCounts
  bound : List Nat

/-- Whatever the block centres, the product of the agreement distributions has tail
`T0 + i` at most `bound[i]`. -/
def ShapeBound (T0 : Nat) (ms : List ColorCounts) (bound : List Nat) : Prop :=
  ∀ hs : List ColorCounts, Forall2 (fun m h => h ∈ simplex (size m)) ms hs →
    ∀ i, i < bound.length →
      tail (T0 + i) (convNest (List.zipWith distL ms hs)) ≤ bound.getD i 0

def ShapeSound (T0 : Nat) (s : Shape) : Prop :=
  ShapeBound T0 s.ms s.bound ∧ s.bound.sum < (s.ms.map tau).prod

theorem total_of_mem_simplex {p : Nat} {h : ColorCounts} (hh : h ∈ simplex p) :
    h.1 + h.2.1 + h.2.2 = p := by
  obtain ⟨x, y, z⟩ := h
  exact (mem_simplex p x y z).mp hh

theorem enc_mem_banks {B : Nat} {ms : List ColorCounts} {banks : List (List Nat)}
    (hb : Forall2 (fun m b => BankFor B m (tau m) b) ms banks) :
    ∀ {hs : List ColorCounts}, Forall2 (fun m h => h ∈ simplex (size m)) ms hs →
      Forall2 (fun D b => enc B D ∈ b) (List.zipWith distL ms hs) banks := by
  induction hb with
  | nil =>
    intro hs hh
    cases hh
    exact Forall2.nil
  | cons hmb _ ih =>
    intro hs hh
    cases hh with
    | cons hh1 hh2 =>
      rw [List.zipWith_cons_cons]
      exact Forall2.cons (by rw [← distP_eq]; exact hmb.1 _ hh1) (ih hh2)

theorem valid_banks {B : Nat} {ms : List ColorCounts} {banks : List (List Nat)}
    (hb : Forall2 (fun m b => BankFor B m (tau m) b) ms banks) :
    Forall2 (fun b τ => ∀ q ∈ b, Valid B τ q) banks (ms.map tau) := by
  induction hb with
  | nil => exact Forall2.nil
  | cons hmb _ ih => exact Forall2.cons hmb.2 ih

theorem sums_zipWith : ∀ {ms hs : List ColorCounts},
    Forall2 (fun m h => h ∈ simplex (size m)) ms hs →
      (List.zipWith distL ms hs).map List.sum = ms.map tau
  | [], [], Forall2.nil => rfl
  | m :: _, h :: _, Forall2.cons hh rest => by
    rw [List.zipWith_cons_cons, List.map_cons, List.map_cons, sums_zipWith rest, distL_sum,
      total_of_mem_simplex hh]
    rfl

/-- **Shapes from banks.** -/
theorem shapeSound_of_banks {B T T0 : Nat} (hB : 2 ≤ B) {s : Shape} {banks : List (List Nat)}
    (hbanks : Forall2 (fun m b => BankFor B m (tau m) b) s.ms banks)
    (hpos : ∀ m ∈ s.ms, 1 ≤ tau m) (hprod : (s.ms.map tau).prod < B - 1)
    (hT : T0 + s.bound.length ≤ T + 1) (hok : shapeOK B T T0 banks s.bound = true)
    (hsum : s.bound.sum < (s.ms.map tau).prod) : ShapeSound T0 s := by
  refine ⟨?_, hsum⟩
  intro hs hhs i hi
  have hmem := enc_mem_prods (enc_mem_banks hbanks hhs)
  have hτpos : ∀ τ ∈ s.ms.map tau, 1 ≤ τ := by
    intro τ hτ
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hτ
    exact hpos m hm
  have h := shapeOK_sound hB (valid_banks hbanks) hτpos hprod hT hok _ hmem i hi
  have hsumD : (convNest (List.zipWith distL s.ms hs)).sum < B - 1 := by
    rw [sum_convNest, sums_zipWith hhs]
    exact hprod
  rw [ptail_enc hB hsumD] at h
  exact h

/-! ## Fitting a shape to a profile -/

/-- The histogram of column type `K`: block `i` of the shape sits on type `σ[i]`; types not
in `σ` get `(0, 0, 0)`. -/
def histOf (σ : List TripleKind) (ms : List ColorCounts) (K : TripleKind) : ColorCounts :=
  ms.getD (σ.idxOf K) (0, 0, 0)

/-- The shape `s`, with its blocks on the column types `σ`, keeps the product set outside the
first three balls, has the block sizes of the profile `p`, and has `L - 3` bounds. -/
def fitOK (n L : Nat) (s : Shape) (p : TripleMultiplicity) (σ : List TripleKind) : Bool :=
  σ.isPerm allKinds && decide (σ.map (histOf σ s.ms) = s.ms) &&
    allKinds.all (fun K => decide (size (histOf σ s.ms K) = kindCount p K)) &&
    decide (capSum (histOf σ s.ms) (fun K => (representative K).1) ≤ n - L) &&
    decide (capSum (histOf σ s.ms) (fun K => (representative K).2.1) ≤ n - L + 1) &&
    decide (capSum (histOf σ s.ms) (fun K => (representative K).2.2) ≤ n - L + 2) &&
    decide (s.bound.length = L - 3)

theorem zipWith_map_map {α β γ δ : Type} (f : β → γ → δ) (g : α → β) (h : α → γ) :
    ∀ l : List α, List.zipWith f (l.map g) (l.map h) = l.map fun x => f (g x) (h x)
  | [] => rfl
  | x :: l => by
    simp only [List.map_cons, List.zipWith_cons_cons, zipWith_map_map f g h l]

theorem forall2_map_map {α β γ : Type} {R : β → γ → Prop} (f : α → β) (g : α → γ) :
    ∀ l : List α, (∀ x ∈ l, R (f x) (g x)) → Forall2 R (l.map f) (l.map g)
  | [], _ => Forall2.nil
  | x :: l, h => Forall2.cons (h x List.mem_cons_self)
      (forall2_map_map f g l fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem sumTo_getD : ∀ l : List Nat, sumTo (fun i => l.getD i 0) l.length = l.sum
  | [] => rfl
  | x :: l => by
    rw [List.length_cons, sumTo_succ_left, List.sum_cons]
    have e := sumTo_getD l
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [e]

/-- **Product certificates.** -/
theorem fitOK_sound {n L : Nat} (hL : 3 ≤ L) (hLn : L ≤ n) {s : Shape}
    (hs : ShapeSound (n - L + 4) s) {p : TripleMultiplicity} {σ : List TripleKind}
    (h : fitOK n L s p σ = true) : Blocked n L p := by
  simp only [fitOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hperm, hmap⟩, hsize⟩, hc0⟩, hc1⟩, hc2⟩, hlen⟩ := h
  have hperm' : σ.Perm allKinds := List.isPerm_iff.mp hperm
  generalize histOf σ s.ms = m at hmap hsize hc0 hc1 hc2 ⊢
  apply blocked_of_product hL hLn m (fun i => s.bound.getD i 0) hc0 hc1 hc2
  · intro hs' hhs i hi
    have hF : Forall2 (fun m h => h ∈ simplex (size m)) s.ms (σ.map hs') := by
      rw [← hmap]
      exact forall2_map_map m hs' σ fun K _ => by
        rw [hsize K (mem_allKinds K)]
        exact hhs K
    have hb := hs.1 (σ.map hs') hF i (by omega)
    rw [← hmap, zipWith_map_map] at hb
    rw [tail_convNest_perm (List.Perm.map (fun K => distL (m K) (hs' K)) hperm'.symm)]
    exact hb
  · have e1 : allKinds.map (blockCount p m) = allKinds.map (tau ∘ m) :=
      map_congr_mem fun K hK => by
        simp only [blockCount, Function.comp_apply, tau, hsize K hK]
    rw [← hlen, sumTo_getD, e1, prod_perm (List.Perm.map (tau ∘ m) hperm'.symm),
      ← List.map_map, hmap]
    exact hs.2

theorem sound_nil (T0 : Nat) : ∀ s ∈ ([] : List Shape), ShapeSound T0 s :=
  fun _ h => absurd h List.not_mem_nil

theorem sound_cons {T0 : Nat} {s : Shape} {l : List Shape} (h : ShapeSound T0 s)
    (t : ∀ s' ∈ l, ShapeSound T0 s') : ∀ s' ∈ s :: l, ShapeSound T0 s' := by
  intro s' hs'
  rcases List.mem_cons.mp hs' with rfl | h'
  · exact h
  · exact t s' h'

theorem sound_append {T0 : Nat} {l₁ l₂ : List Shape} (h₁ : ∀ s ∈ l₁, ShapeSound T0 s)
    (h₂ : ∀ s ∈ l₂, ShapeSound T0 s) : ∀ s ∈ l₁ ++ l₂, ShapeSound T0 s := by
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact h₁ s h
  · exact h₂ s h

/-! ## Certificates -/

/-- The test that blocks one profile. -/
inductive Cert
  /-- `outsideThree` exceeds the volume of the later balls. -/
  | volume
  /-- Balls `4, …, 3 + k` one at a time, the later ones by volume. -/
  | separate
  /-- Shape `j` of the table, with block `i` on column type `σ[i]`. -/
  | product (σ : List TripleKind) (j : Nat)
  /-- Entry `j` of the environment's assumed profiles: not tested here. -/
  | assumed (j : Nat)

/-- Everything a certificate is checked against. -/
structure Env where
  /-- Dimension. -/
  n : Nat
  /-- Length of the burning sequence. -/
  L : Nat
  /-- Packing width of the evaluators of `TernaryTwoCentreCheck`. -/
  β : Nat
  /-- At least the volume of the balls after the third. -/
  cap3 : Nat
  /-- Number of balls taken one at a time in the separate test. -/
  k : Nat
  /-- At least the volume of the balls after ball `3 + k`. -/
  capK : Nat
  /-- The shapes of the product test. -/
  table : List Shape
  /-- Profiles whose blocking is a hypothesis of `no_cover_of_certs`. -/
  assumed : List TripleMultiplicity

/-- The evaluators, capacities and shapes are sound. -/
structure EnvSound (E : Env) : Prop where
  hkL : 3 + E.k ≤ E.L
  hLn : E.L ≤ E.n
  hβ : 0 < E.β
  hnd0 : increasing (boxIdx (capsT E.n E.L 0)) = true
  hndK : ∀ j, j < E.k → increasing (boxIdx (capsT E.n E.L (3 + j))) = true
  h3 : 3 ^ E.n < 2 ^ E.β - 1
  hcap3 : (ballSlice E.n 0 (E.L - 3)).sum ≤ E.cap3
  hcapK : (ballSlice E.n 0 (E.L - 3 - E.k)).sum ≤ E.capK
  htable : ∀ s ∈ E.table, ShapeSound (E.n - E.L + 4) s

/-- Check the certificate of the profile `(x, a, b, c, n - x - a - b - c)`. -/
def certOK (E : Env) (x a b c : Nat) : Cert → Bool
  | .volume =>
    decide (E.cap3 < evalThree E.β (capsT E.n E.L 0) x a b c (E.n - x - a - b - c) % (2 ^ E.β - 1))
  | .separate =>
    decide ((E.k - 1) * (evalThree E.β (capsT E.n E.L 0) x a b c (E.n - x - a - b - c) %
        (2 ^ E.β - 1)) + E.capK <
      sumTo (fun j => minFour E.β (capsT E.n E.L (3 + j)) x a b c (E.n - x - a - b - c)) E.k)
  | .product σ j =>
    decide (j < E.table.length) &&
      fitOK E.n E.L (E.table.getD j ⟨[], []⟩) (x, a, b, c, E.n - x - a - b - c) σ
  | .assumed j => decide (E.assumed[j]? = some (x, a, b, c, E.n - x - a - b - c))

theorem sumTo_mono_lt {f g : Nat → Nat} : ∀ {k : Nat}, (∀ j, j < k → f j ≤ g j) →
    sumTo f k ≤ sumTo g k
  | 0, _ => Nat.le_refl _
  | k + 1, h => by
    simp only [sumTo]
    exact Nat.add_le_add (sumTo_mono_lt fun j hj => h j (by omega)) (h k (by omega))

theorem certOK_sound {E : Env} (hE : EnvSound E) (hA : ∀ p ∈ E.assumed, Blocked E.n E.L p)
    {x a b c d : Nat} (hp : x + a + b + c + d = E.n) {cert : Cert}
    (h : certOK E x a b c cert = true) : Blocked E.n E.L (x, a, b, c, d) := by
  have hd : E.n - x - a - b - c = d := by omega
  have hU := evalThree_mass hE.hβ hE.hnd0 hE.h3 x a b c d hp
  have hL : 3 ≤ E.L := by have := hE.hkL; omega
  cases cert with
  | volume =>
    simp only [certOK, hd, decide_eq_true_eq] at h
    rw [hU] at h
    exact blocked_of_volume hL hE.hLn (Nat.lt_of_le_of_lt hE.hcap3 h)
  | separate =>
    simp only [certOK, hd, decide_eq_true_eq] at h
    rw [hU] at h
    apply blocked_of_separate hE.hkL hE.hLn
    intro hs hhs
    have hmin : sumTo (fun j => minFour E.β (capsT E.n E.L (3 + j)) x a b c d) E.k ≤
        sumTo (fun j => outsideFour E.n E.L (3 + j) (x, a, b, c, d) (hs j)) E.k :=
      sumTo_mono_lt fun j hj => minFour_le hE.hβ (hE.hndK j hj) hE.h3 x a b c d hp (hs j) (hhs j hj)
    have := hE.hcapK
    omega
  | product σ j =>
    simp only [certOK, hd, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hj, hfit⟩ := h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hfit
    exact fitOK_sound hL hE.hLn (hE.htable _ (List.getElem_mem hj)) hfit
  | assumed j =>
    simp only [certOK, hd, decide_eq_true_eq] at h
    exact hA _ (List.mem_of_getElem? h)

/-! ## Shards

A shard is a run of profiles inside one cell (`leavesOK`), a run of cells inside one row
(`cellsOK`) or a run of whole rows (`rowsOK`), each with its certificates. A shard proves a
segment (`LeavesSeg`, `CellsSeg` or `RowsSeg`), which mentions no certificate. Segments join
end to end, and the complete segment of a cell or a row is a segment one level up, so shards
can be checked in any modules and assembled afterwards. -/

/-- `certs` certifies the profiles `(x, a, b, c, ·)` for `c = c0, c0 + 1, …`. -/
def leavesOK (E : Env) (x a b : Nat) : Nat → List Cert → Bool
  | _, [] => true
  | c, cert :: rest => certOK E x a b c cert && leavesOK E x a b (c + 1) rest

/-- The cells `b0, b0 + 1, …` of the row `(x, a)`, each with all its certificates. -/
def cellsOK (E : Env) (x a : Nat) : Nat → List (List Cert) → Bool
  | _, [] => true
  | b, certs :: rest =>
    decide (E.n - x - a - b + 1 ≤ certs.length) && leavesOK E x a b 0 certs &&
      cellsOK E x a (b + 1) rest

/-- The rows `a0, a0 + 1, …` with leading multiplicity `x`, each with all its cells. -/
def rowsOK (E : Env) (x : Nat) : Nat → List (List (List Cert)) → Bool
  | _, [] => true
  | a, certss :: rest =>
    decide (E.n - x - a + 1 ≤ certss.length) && cellsOK E x a 0 certss && rowsOK E x (a + 1) rest

/-- Profiles `c0 ≤ c < c1` of the cell `(x, a, b)` pass their checks. -/
def LeavesSeg (E : Env) (x a b c0 c1 : Nat) : Prop :=
  ∀ c, c0 ≤ c → c < c1 → ∃ cert, certOK E x a b c cert = true

/-- Cells `b0 ≤ b < b1` of the row `(x, a)` pass the checks of all their profiles. -/
def CellsSeg (E : Env) (x a b0 b1 : Nat) : Prop :=
  ∀ b, b0 ≤ b → b < b1 → LeavesSeg E x a b 0 (E.n - x - a - b + 1)

/-- Rows `a0 ≤ a < a1` with leading multiplicity `x` pass the checks of all their cells. -/
def RowsSeg (E : Env) (x a0 a1 : Nat) : Prop :=
  ∀ a, a0 ≤ a → a < a1 → CellsSeg E x a 0 (E.n - x - a + 1)

/-- Leading multiplicities `0 ≤ x < m` pass the checks of all their rows. -/
def AllRows (E : Env) (m : Nat) : Prop :=
  ∀ x, x < m → RowsSeg E x 0 (E.n - x + 1)

theorem leavesSeg_trans {E : Env} {x a b c0 c1 c2 : Nat} (h₁ : LeavesSeg E x a b c0 c1)
    (h₂ : LeavesSeg E x a b c1 c2) : LeavesSeg E x a b c0 c2 := by
  intro c h0 h2
  by_cases hlt : c < c1
  · exact h₁ c h0 hlt
  · exact h₂ c (by omega) h2

theorem cellsSeg_trans {E : Env} {x a b0 b1 b2 : Nat} (h₁ : CellsSeg E x a b0 b1)
    (h₂ : CellsSeg E x a b1 b2) : CellsSeg E x a b0 b2 := by
  intro b h0 h2
  by_cases hlt : b < b1
  · exact h₁ b h0 hlt
  · exact h₂ b (by omega) h2

theorem rowsSeg_trans {E : Env} {x a0 a1 a2 : Nat} (h₁ : RowsSeg E x a0 a1)
    (h₂ : RowsSeg E x a1 a2) : RowsSeg E x a0 a2 := by
  intro a h0 h2
  by_cases hlt : a < a1
  · exact h₁ a h0 hlt
  · exact h₂ a (by omega) h2

theorem leavesSeg_of_leavesOK {E : Env} {x a b : Nat} : ∀ {c0 c1 : Nat} {certs : List Cert},
    leavesOK E x a b c0 certs = true → c0 + certs.length = c1 → LeavesSeg E x a b c0 c1
  | _, _, [], _, hk => fun c h0 h1 => absurd h1 (by simp only [List.length_nil] at hk; omega)
  | c0, c1, cert :: rest, hs, hk => by
    simp only [leavesOK, Bool.and_eq_true] at hs
    have hr := leavesSeg_of_leavesOK hs.2
      (show c0 + 1 + rest.length = c1 by rw [← hk, List.length_cons]; omega)
    intro c h0 h1
    by_cases he : c = c0
    · exact ⟨cert, by rw [he]; exact hs.1⟩
    · exact hr c (by omega) h1

/-- The complete segment of the cell `b` is a segment of cells. -/
theorem cellsSeg_of_leaves {E : Env} {x a b b1 m : Nat} (h : LeavesSeg E x a b 0 m)
    (hm : E.n - x - a - b + 1 ≤ m) (hk : b + 1 = b1) : CellsSeg E x a b b1 := by
  intro b' h0 h1
  rw [show b' = b by omega]
  exact fun c hc0 hc1 => h c hc0 (by omega)

theorem cellsSeg_of_cellsOK {E : Env} {x a : Nat} : ∀ {b0 b1 : Nat} {certss : List (List Cert)},
    cellsOK E x a b0 certss = true → b0 + certss.length = b1 → CellsSeg E x a b0 b1
  | _, _, [], _, hk => fun b h0 h1 => absurd h1 (by simp only [List.length_nil] at hk; omega)
  | b0, b1, certs :: rest, hs, hk => by
    simp only [cellsOK, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨hlen, hleaves⟩, hrest⟩ := hs
    exact cellsSeg_trans
      (cellsSeg_of_leaves (leavesSeg_of_leavesOK hleaves (Nat.zero_add _)) hlen rfl)
      (cellsSeg_of_cellsOK hrest (by rw [← hk, List.length_cons]; omega))

/-- The complete segment of the row `a` is a segment of rows. -/
theorem rowsSeg_of_cells {E : Env} {x a a1 m : Nat} (h : CellsSeg E x a 0 m)
    (hm : E.n - x - a + 1 ≤ m) (hk : a + 1 = a1) : RowsSeg E x a a1 := by
  intro a' h0 h1
  rw [show a' = a by omega]
  exact fun b hb0 hb1 => h b hb0 (by omega)

theorem rowsSeg_of_rowsOK {E : Env} {x : Nat} : ∀ {a0 a1 : Nat} {rows : List (List (List Cert))},
    rowsOK E x a0 rows = true → a0 + rows.length = a1 → RowsSeg E x a0 a1
  | _, _, [], _, hk => fun a h0 h1 => absurd h1 (by simp only [List.length_nil] at hk; omega)
  | a0, a1, certss :: rest, hs, hk => by
    simp only [rowsOK, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨hlen, hcells⟩, hrest⟩ := hs
    exact rowsSeg_trans
      (rowsSeg_of_cells (cellsSeg_of_cellsOK hcells (Nat.zero_add _)) hlen rfl)
      (rowsSeg_of_rowsOK hrest (by rw [← hk, List.length_cons]; omega))

theorem allRows_zero (E : Env) : AllRows E 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem allRows_succ {E : Env} {x x1 m : Nat} (h : AllRows E x) (hx : RowsSeg E x 0 m)
    (hm : E.n - x + 1 ≤ m) (hk : x + 1 = x1) : AllRows E x1 := by
  intro x' hx'
  by_cases hlt : x' < x
  · exact h x' hlt
  · rw [show x' = x by omega]
    exact fun a ha0 ha1 => hx a ha0 (by omega)

/-! ## The criterion -/

/-- **Certified criterion.** If the assumed profiles are blocked, so is every profile, and
`H(n,3)` has no burning sequence of length `L`. -/
theorem no_cover_of_certs {E : Env} (hE : EnvSound E) (hA : ∀ p ∈ E.assumed, Blocked E.n E.L p)
    {m : Nat} (hrows : AllRows E m) (hm : E.n + 1 ≤ m) : ¬ HasHammingBurningCover E.n E.L := by
  apply no_cover_of_blocked E.n E.L (by have := hE.hkL; omega)
  intro x a b c d hp
  obtain ⟨cert, hcert⟩ := hrows x (by omega) a (Nat.zero_le _) (by omega) b (Nat.zero_le _)
    (by omega) c (Nat.zero_le _) (by omega)
  exact certOK_sound hE hA hp hcert

end ProductCheck

#print axioms ProductCheck.shapeSound_of_banks
#print axioms ProductCheck.fitOK_sound
#print axioms ProductCheck.certOK_sound
#print axioms ProductCheck.no_cover_of_certs
