import MathProofs.ErdosGyarfas.DiameterFour.Basic

/-!
# Kernel-checked completion certificates (PR #140)

The enumerations of `research/eg-diameter-four-hubs/` fix a labelled *chart* (every edge near a
root) and then show that no set of remaining edges completes it to a graph with the required
degrees, no `C₄`, no `C₈` and diameter at most four. This file gives a checker for such
refutations, evaluated by the Lean kernel (`decide +kernel`), and proves it sound
(`check_sound`).

**Completions.** A *completion* is a graph `H` on `Fin n` whose degrees are the targets
`degOf ex` (three, except at the listed exceptions), with no `C₄`, no `C₈` and diameter at most
four (`IsCompletion`).

**States.** A search state is three bit masks: `P` (pairs known to be edges), `A` (pairs known
to be non-edges) and `S` (*saturated* vertices, whose every edge is in `P`). A pair mask over
`n` vertices stores the pair `(i, j)` at bit `n * i + j` (`pb`). `Inv H P A S` says that the
state is correct for `H`.

**Certificates.** A certificate (`Cert`) is a tree:

* `split i j yes no`: either `ij` is an edge (continue with `yes`, `ij` added to `P`) or not
  (continue with `no`, `ij` added to `A`);
* `sat u l next`: the list `l` holds `deg u` distinct `P`-neighbours of `u` (all below `n`), so
  `u` is saturated;
* `cyc4 a b c d` and `cyc8 …`: a `C₄` or a `C₈` inside `P`;
* `deg u l`: every possible neighbour of `u` is in `l`, which is shorter than `deg u`;
* `far u v`: the radius-two balls of `u` and `v` in the graph of possible edges (`poss`) are
  disjoint, so `u` and `v` are at distance more than four;
* `hole k`: the state is the `k`-th state of a list `R` of states refuted separately (this
  splits a large certificate into kernel checks of moderate size).

The possible neighbours of `u` (`poss`) are its `P`-neighbours if `u` is saturated, and otherwise
its `P`-neighbours together with every vertex other than `u` that is neither excluded by `A` nor
saturated.

The checker (`check`) and its helpers are written with the recursors `Cert.rec`, `List.rec` and
`Nat.rec` and the kernel-accelerated operations on natural numbers, so that the kernel evaluates
them quickly; their equations hold by `rfl`. The certificates themselves are untrusted data,
produced by an external search; only `check` and `check_sound` matter.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.Completion

open SimpleGraph

/-! ### Bit masks -/

/-- Bit `k` of `m`, written with the kernel-accelerated primitives (`tb_eq`). -/
def tb (m k : ℕ) : Bool := Nat.beq (Nat.land 1 (Nat.shiftRight m k)) 1

theorem tb_eq (m k : ℕ) : tb m k = m.testBit k := by
  have hle : Nat.land 1 (Nat.shiftRight m k) ≤ 1 := Nat.and_le_left
  unfold tb Nat.testBit
  change Nat.beq (Nat.land 1 (Nat.shiftRight m k)) 1 = (Nat.land 1 (Nat.shiftRight m k) != 0)
  rcases (show Nat.land 1 (Nat.shiftRight m k) = 0 ∨ Nat.land 1 (Nat.shiftRight m k) = 1 by
    omega) with h | h <;> rw [h] <;> rfl

/-- The pair `(i, j)` of a pair mask over `n` vertices: bit `n * i + j`. -/
def pb (n m i j : ℕ) : Bool := tb m (Nat.add (Nat.mul n i) j)

/-- The mask of the vertices `0, …, n - 1`. -/
def fullM (n : ℕ) : ℕ := Nat.sub (Nat.shiftLeft 1 n) 1

/-- Row `i` of a pair mask over `n` vertices: its bit `j` is the pair `(i, j)`. -/
def row (n m i : ℕ) : ℕ := Nat.land (Nat.shiftRight m (Nat.mul n i)) (fullM n)

/-- The pair mask `m` with the pair `{i, j}` added (both orders). -/
def addPair (n m i j : ℕ) : ℕ :=
  Nat.lor m (Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul n i) j))
    (Nat.shiftLeft 1 (Nat.add (Nat.mul n j) i)))

/-- The degree target of `u`: `3`, unless `u` is listed in `ex` with another degree. -/
noncomputable def degOf (ex : List (ℕ × ℕ)) (u : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 3 (fun e _ ih => cond (Nat.beq u e.1) e.2 ih) ex

/-- The possible neighbours of `u` in the state `(P, A, S)`, as a mask over the vertices. -/
def poss (n P A S u : ℕ) : ℕ :=
  cond (tb S u) (row n P u)
    (Nat.lor (row n P u)
      (Nat.xor (fullM n) (Nat.land (Nat.lor (Nat.lor (row n A u) S) (Nat.shiftLeft 1 u))
        (fullM n))))

/-- The union of `poss w` over the set bits `w` of a mask (at most `fuel` of them, highest
first). -/
noncomputable def unionPoss (n P A S fuel : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ ih mask => cond (Nat.beq mask 0) 0
      (Nat.lor (poss n P A S (Nat.log2 mask))
        (ih (Nat.xor mask (Nat.shiftLeft 1 (Nat.log2 mask)))))) fuel

/-- The radius-two ball of `u` in the graph of possible edges. -/
noncomputable def ball2 (n P A S u : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.shiftLeft 1 u) (poss n P A S u))
    (unionPoss n P A S n (Nat.lor (Nat.shiftLeft 1 u) (poss n P A S u)))

/-! ### Lists -/

/-- `a ∈ l`, as a Boolean (kernel-friendly). -/
noncomputable def elemB (a : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun b _ ih => or (Nat.beq a b) ih) l

/-- `l` has no duplicates, as a Boolean (kernel-friendly). -/
noncomputable def nodupB (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a r ih => and (not (elemB a r)) ih) l

/-- Every element `a` of `l` is a `P`-neighbour of `u`. -/
noncomputable def allNbr (n P u : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih => and (pb n P u a) ih) l

/-- Every element of `l` is below `n`. -/
noncomputable def allLt (n : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih => and (Nat.blt a n) ih) l

/-- The length of `l` (kernel-friendly). -/
noncomputable def lenB (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) l

/-- The mask of the elements of `l`. -/
noncomputable def listMask (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.lor (Nat.shiftLeft 1 a) ih) l

/-- The `k`-th state of `R`, or `(0, 0, 0)`. -/
noncomputable def nth (R : List (ℕ × ℕ × ℕ)) : ℕ → ℕ × ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ × ℕ × ℕ) (fun _ => (0, 0, 0))
    (fun a _ ih k => Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) a (fun k' _ => ih k') k) R

/-- The length of `R` (kernel-friendly). -/
noncomputable def lenR (R : List (ℕ × ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) R

/-! ### Certificates and the checker -/

/-- A refutation certificate (see the module docstring). -/
inductive Cert where
  | split (i j : ℕ) (yes no : Cert)
  | sat (u : ℕ) (l : List ℕ) (next : Cert)
  | cyc4 (a b c d : ℕ)
  | cyc8 (a b c d e f g h : ℕ)
  | deg (u : ℕ) (l : List ℕ)
  | far (u v : ℕ)
  | hole (k : ℕ)

/-- The checker: `check n R ex c P A S = true` if the certificate `c` refutes the state
`(P, A, S)` for completions on `Fin n` with degree targets `degOf ex`, given that the states
in `R` are refuted (`check_sound`). -/
noncomputable def check (n : ℕ) (R : List (ℕ × ℕ × ℕ)) (ex : List (ℕ × ℕ)) :
    Cert → ℕ → ℕ → ℕ → Bool :=
  Cert.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun i j _ _ ihy ihn P A S =>
      and (and (Nat.blt i n) (Nat.blt j n))
        (and (ihy (addPair n P i j) A S) (ihn P (addPair n A i j) S)))
    (fun u l _ ih P A S =>
      and (and (Nat.blt u n) (and (and (allLt n l) (nodupB l)) (and (allNbr n P u l)
        (Nat.beq (lenB l) (degOf ex u)))))
        (ih P A (Nat.lor S (Nat.shiftLeft 1 u))))
    (fun a b c d P _ _ =>
      and (allLt n [a, b, c, d])
        (and (and (and (pb n P a b) (pb n P b c)) (and (pb n P c d) (pb n P d a)))
          (and (not (Nat.beq a c)) (not (Nat.beq b d)))))
    (fun a b c d e f g h P _ _ =>
      and (allLt n [a, b, c, d, e, f, g, h])
        (and (and (and (and (pb n P a b) (pb n P b c)) (and (pb n P c d) (pb n P d e)))
          (and (and (pb n P e f) (pb n P f g)) (and (pb n P g h) (pb n P h a))))
          (nodupB [a, b, c, d, e, f, g, h])))
    (fun u l P A S =>
      and (Nat.blt u n)
        (and (Nat.beq (Nat.land (poss n P A S u) (Nat.xor (fullM n) (listMask l))) 0)
          (Nat.blt (lenB l) (degOf ex u))))
    (fun u v P A S =>
      and (and (Nat.blt u n) (Nat.blt v n))
        (Nat.beq (Nat.land (ball2 n P A S u) (ball2 n P A S v)) 0))
    (fun k P A S =>
      and (Nat.blt k (lenR R))
        (and (Nat.beq P (nth R k).1) (and (Nat.beq A (nth R k).2.1) (Nat.beq S (nth R k).2.2))))

theorem check_split (n : ℕ) (R : List (ℕ × ℕ × ℕ)) (ex : List (ℕ × ℕ)) (i j : ℕ)
    (y z : Cert) (P A S : ℕ) :
    check n R ex (.split i j y z) P A S =
      (and (and (Nat.blt i n) (Nat.blt j n))
        (and (check n R ex y (addPair n P i j) A S) (check n R ex z P (addPair n A i j) S))) :=
  rfl

theorem check_sat (n : ℕ) (R : List (ℕ × ℕ × ℕ)) (ex : List (ℕ × ℕ)) (u : ℕ) (l : List ℕ)
    (c : Cert) (P A S : ℕ) :
    check n R ex (.sat u l c) P A S =
      (and (and (Nat.blt u n) (and (and (allLt n l) (nodupB l)) (and (allNbr n P u l)
        (Nat.beq (lenB l) (degOf ex u)))))
        (check n R ex c P A (Nat.lor S (Nat.shiftLeft 1 u)))) :=
  rfl

theorem check_cyc4 (n : ℕ) (R : List (ℕ × ℕ × ℕ)) (ex : List (ℕ × ℕ)) (a b c d P A S : ℕ) :
    check n R ex (.cyc4 a b c d) P A S =
      (and (allLt n [a, b, c, d])
        (and (and (and (pb n P a b) (pb n P b c)) (and (pb n P c d) (pb n P d a)))
          (and (not (Nat.beq a c)) (not (Nat.beq b d))))) :=
  rfl

theorem check_cyc8 (n : ℕ) (R : List (ℕ × ℕ × ℕ)) (ex : List (ℕ × ℕ))
    (a b c d e f g h P A S : ℕ) :
    check n R ex (.cyc8 a b c d e f g h) P A S =
      (and (allLt n [a, b, c, d, e, f, g, h])
        (and (and (and (and (pb n P a b) (pb n P b c)) (and (pb n P c d) (pb n P d e)))
          (and (and (pb n P e f) (pb n P f g)) (and (pb n P g h) (pb n P h a))))
          (nodupB [a, b, c, d, e, f, g, h]))) :=
  rfl

theorem check_deg (n : ℕ) (R : List (ℕ × ℕ × ℕ)) (ex : List (ℕ × ℕ)) (u : ℕ) (l : List ℕ)
    (P A S : ℕ) :
    check n R ex (.deg u l) P A S =
      (and (Nat.blt u n)
        (and (Nat.beq (Nat.land (poss n P A S u) (Nat.xor (fullM n) (listMask l))) 0)
          (Nat.blt (lenB l) (degOf ex u)))) :=
  rfl

theorem check_far (n : ℕ) (R : List (ℕ × ℕ × ℕ)) (ex : List (ℕ × ℕ)) (u v P A S : ℕ) :
    check n R ex (.far u v) P A S =
      (and (and (Nat.blt u n) (Nat.blt v n))
        (Nat.beq (Nat.land (ball2 n P A S u) (ball2 n P A S v)) 0)) :=
  rfl

theorem check_hole (n : ℕ) (R : List (ℕ × ℕ × ℕ)) (ex : List (ℕ × ℕ)) (k P A S : ℕ) :
    check n R ex (.hole k) P A S =
      (and (Nat.blt k (lenR R))
        (and (Nat.beq P (nth R k).1) (and (Nat.beq A (nth R k).2.1) (Nat.beq S (nth R k).2.2)))) :=
  rfl

/-! ### Completions and correct states -/

/-- `H` is a *completion* for the degree targets `degOf ex`: every vertex `u` has degree
`degOf ex u`, there is no `C₄` and no `C₈`, and the diameter is at most four. -/
structure IsCompletion {n : ℕ} (ex : List (ℕ × ℕ)) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] : Prop where
  degree : ∀ u : Fin n, H.degree u = degOf ex u
  no4 : ¬HasCycleOfLength H 4
  no8 : ¬HasCycleOfLength H 8
  diam : DiamLE H 4

/-- The state `(P, A, S)` is correct for `H`: `P` holds edges of `H` (in both orders), `A`
holds non-edges, and every edge at a vertex of `S` is in `P`. -/
structure Inv {n : ℕ} (H : SimpleGraph (Fin n)) (P A S : ℕ) : Prop where
  pos : ∀ i j : Fin n, pb n P i j = true → H.Adj i j
  neg : ∀ i j : Fin n, pb n A i j = true → ¬H.Adj i j
  symm : ∀ i j : Fin n, pb n P i j = true → pb n P j i = true
  sat : ∀ u w : Fin n, tb S u = true → H.Adj u w → pb n P u w = true

/-- The state `st = (P, A, S)` is *refuted*: it is correct for no completion. -/
def Refuted (n : ℕ) (ex : List (ℕ × ℕ)) (st : ℕ × ℕ × ℕ) : Prop :=
  ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], IsCompletion ex H →
    Inv H st.1 st.2.1 st.2.2 → False

/-! ### Bit lemmas -/

theorem tb_lor (x y k : ℕ) : tb (Nat.lor x y) k = (tb x k || tb y k) := by
  rw [tb_eq, tb_eq, tb_eq]; exact Nat.testBit_or x y k

theorem tb_land (x y k : ℕ) : tb (Nat.land x y) k = (tb x k && tb y k) := by
  rw [tb_eq, tb_eq, tb_eq]; exact Nat.testBit_and x y k

theorem tb_xor (x y k : ℕ) : tb (Nat.xor x y) k = (tb x k ^^ tb y k) := by
  rw [tb_eq, tb_eq, tb_eq]; exact Nat.testBit_xor x y k

theorem tb_shiftRight (m s k : ℕ) : tb (Nat.shiftRight m s) k = tb m (s + k) := by
  rw [tb_eq, tb_eq]; exact Nat.testBit_shiftRight m

theorem tb_one_shiftLeft (a k : ℕ) : tb (Nat.shiftLeft 1 a) k = decide (a = k) := by
  rw [tb_eq]
  change (1 <<< a).testBit k = _
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem tb_zero (k : ℕ) : tb 0 k = false := by
  rw [tb_eq]; exact Nat.zero_testBit k

theorem tb_fullM (n k : ℕ) : tb (fullM n) k = decide (k < n) := by
  rw [tb_eq]
  change (1 <<< n - 1).testBit k = _
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

theorem tb_row {n : ℕ} (m i : ℕ) {j : ℕ} (hj : j < n) : tb (row n m i) j = pb n m i j := by
  unfold row pb
  rw [tb_land, tb_shiftRight, tb_fullM]
  simp [hj]

theorem tb_row_ge {n : ℕ} (m i : ℕ) {j : ℕ} (hj : n ≤ j) : tb (row n m i) j = false := by
  unfold row
  rw [tb_land, tb_fullM]
  simp [Nat.not_lt.mpr hj]

theorem idx_inj {n i j a b : ℕ} (hj : j < n) (hb : b < n) (h : n * i + j = n * a + b) :
    i = a ∧ j = b := by
  have hn : 0 < n := by omega
  have h1 : (n * i + j) / n = i := by
    rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hj, Nat.add_zero]
  have h2 : (n * a + b) / n = a := by
    rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hb, Nat.add_zero]
  have hia : i = a := by rw [← h1, h, h2]
  subst hia
  exact ⟨rfl, by omega⟩

theorem beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  cases h : Nat.beq a b
  · simp only [true_iff]; intro e; subst e; simp at h
  · simp only [Bool.true_eq_false, false_iff, not_not]; exact Nat.eq_of_beq_eq_true h

theorem pb_addPair {n : ℕ} (m : ℕ) {i j a b : ℕ} (hi : i < n) (hj : j < n) (ha : a < n)
    (hb : b < n) :
    pb n (addPair n m i j) a b = (pb n m a b || (decide (i = a) && decide (j = b)) ||
      (decide (j = a) && decide (i = b))) := by
  unfold addPair pb
  rw [tb_lor, tb_lor, tb_one_shiftLeft, tb_one_shiftLeft]
  have e1 : (Nat.add (Nat.mul n i) j = Nat.add (Nat.mul n a) b) ↔ (i = a ∧ j = b) :=
    ⟨fun e => idx_inj hj hb e, by rintro ⟨rfl, rfl⟩; rfl⟩
  have e2 : (Nat.add (Nat.mul n j) i = Nat.add (Nat.mul n a) b) ↔ (j = a ∧ i = b) :=
    ⟨fun e => idx_inj hi hb e, by rintro ⟨rfl, rfl⟩; rfl⟩
  rw [decide_eq_decide.mpr e1, decide_eq_decide.mpr e2, Bool.decide_and, Bool.decide_and,
    Bool.or_assoc]

/-! ### Lists -/

theorem elemB_iff (a : ℕ) (l : List ℕ) : elemB a l = true ↔ a ∈ l := by
  induction l with
  | nil => simp [elemB]
  | cons b r ih =>
    change (Nat.beq a b || elemB a r) = true ↔ _
    rw [Bool.or_eq_true, ih, Nat.beq_eq, List.mem_cons]

theorem nodupB_iff (l : List ℕ) : nodupB l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodupB]
  | cons a r ih =>
    change (!(elemB a r) && nodupB r) = true ↔ _
    rw [Bool.and_eq_true, ih, Bool.not_eq_true', ← Bool.not_eq_true, elemB_iff, List.nodup_cons]

theorem allNbr_iff (n P u : ℕ) (l : List ℕ) :
    allNbr n P u l = true ↔ ∀ a ∈ l, pb n P u a = true := by
  induction l with
  | nil => simp [allNbr]
  | cons a r ih =>
    change (pb n P u a && allNbr n P u r) = true ↔ _
    rw [Bool.and_eq_true, ih, List.forall_mem_cons]

theorem allLt_iff (n : ℕ) (l : List ℕ) : allLt n l = true ↔ ∀ a ∈ l, a < n := by
  induction l with
  | nil => simp [allLt]
  | cons a r ih =>
    change (Nat.blt a n && allLt n r) = true ↔ _
    rw [Bool.and_eq_true, ih, List.forall_mem_cons, Nat.blt_eq]

theorem lenB_eq (l : List ℕ) : lenB l = l.length := by
  induction l with
  | nil => rfl
  | cons a r ih => change Nat.succ (lenB r) = _; rw [ih]; rfl

theorem tb_listMask (l : List ℕ) (k : ℕ) : tb (listMask l) k = true ↔ k ∈ l := by
  induction l with
  | nil => simp [listMask, tb_zero]
  | cons a r ih =>
    change tb (Nat.lor (Nat.shiftLeft 1 a) (listMask r)) k = true ↔ _
    rw [tb_lor, tb_one_shiftLeft, Bool.or_eq_true, ih, decide_eq_true_iff, List.mem_cons, eq_comm]

theorem lenR_eq (R : List (ℕ × ℕ × ℕ)) : lenR R = R.length := by
  induction R with
  | nil => rfl
  | cons a r ih => change Nat.succ (lenR r) = _; rw [ih]; rfl

theorem nth_mem : ∀ (R : List (ℕ × ℕ × ℕ)) (k : ℕ), k < R.length → nth R k ∈ R
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: r, 0, _ => List.mem_cons_self
  | a :: r, k + 1, h => List.mem_cons_of_mem a (nth_mem r k (by simpa using h))

/-- The vertices of `Fin n` listed in `l`. -/
def finsetOf (n : ℕ) (l : List ℕ) : Finset (Fin n) := Finset.univ.filter fun w => w.val ∈ l

theorem card_finsetOf_le (n : ℕ) (l : List ℕ) : (finsetOf n l).card ≤ l.length := by
  have hsub : (finsetOf n l).map Fin.valEmbedding ⊆ l.toFinset := by
    intro x hx
    simp only [finsetOf, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact List.mem_toFinset.mpr hw
  calc (finsetOf n l).card = ((finsetOf n l).map Fin.valEmbedding).card := (Finset.card_map _).symm
    _ ≤ l.toFinset.card := Finset.card_le_card hsub
    _ ≤ l.length := List.toFinset_card_le l

theorem card_finsetOf_eq (n : ℕ) {l : List ℕ} (hlt : ∀ a ∈ l, a < n) (hnd : l.Nodup) :
    (finsetOf n l).card = l.length := by
  have heq : (finsetOf n l).map Fin.valEmbedding = l.toFinset := by
    ext x
    simp only [finsetOf, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, List.mem_toFinset]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hx; exact ⟨⟨x, hlt x hx⟩, hx, rfl⟩
  rw [← Finset.card_map, heq, List.toFinset_card_of_nodup hnd]

/-! ### Soundness -/

section Sound

variable {n : ℕ} {H : SimpleGraph (Fin n)}

/-- Every neighbour of `u` is a possible neighbour. -/
theorem poss_sound {P A S : ℕ} (hI : Inv H P A S) {u w : Fin n} (h : H.Adj u w) :
    tb (poss n P A S u) w = true := by
  unfold poss
  cases hS : tb S u
  · simp only [Bool.cond_false]
    rw [tb_lor, tb_xor, tb_land, tb_lor, tb_lor, tb_row P u w.isLt, tb_row A u w.isLt,
      tb_fullM, tb_one_shiftLeft]
    by_cases hP : pb n P u w = true
    · simp [hP]
    · have hA : pb n A u w = false := by
        cases hA : pb n A u w
        · rfl
        · exact absurd h (hI.neg u w hA)
      have hSw : tb S w = false := by
        cases hSw : tb S w
        · rfl
        · exact absurd (hI.symm w u (hI.sat w u hSw h.symm)) hP
      have huw : ¬(u.val = w.val) := fun e => H.ne_of_adj h (Fin.ext e)
      simp [hA, hSw, huw, w.isLt]
  · simp only [Bool.cond_true]
    rw [tb_row P u w.isLt]
    exact hI.sat u w hS h

theorem poss_lt {P A S u : ℕ} (k : ℕ) (hk : n ≤ k) : tb (poss n P A S u) k = false := by
  unfold poss
  cases tb S u
  · simp only [Bool.cond_false]
    rw [tb_lor, tb_xor, tb_land, tb_row_ge P u hk, tb_fullM]
    simp [Nat.not_lt.mpr hk]
  · simp only [Bool.cond_true]
    exact tb_row_ge P u hk

theorem lt_of_tb_false {x : ℕ} (m : ℕ) (h : ∀ k, m ≤ k → tb x k = false) : x < 2 ^ m :=
  Nat.lt_pow_two_of_testBit x fun k hk => by rw [← tb_eq]; exact h k hk

/-- `unionPoss` covers `poss w` for every set bit `w` of the mask. -/
theorem tb_unionPoss {P A S : ℕ} :
    ∀ (fuel mask : ℕ), mask < 2 ^ fuel → ∀ w x, tb mask w = true →
      tb (poss n P A S w) x = true → tb (unionPoss n P A S fuel mask) x = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro mask hm w x hw _
    have : mask = 0 := by simpa using hm
    subst this
    rw [tb_zero] at hw
    exact absurd hw Bool.false_ne_true
  | succ f ih =>
    intro mask hm w x hw hx
    have h0 : mask ≠ 0 := by
      rintro rfl
      rw [tb_zero] at hw
      exact absurd hw Bool.false_ne_true
    change tb (cond (Nat.beq mask 0) 0
      (Nat.lor (poss n P A S (Nat.log2 mask))
        (unionPoss n P A S f (Nat.xor mask (Nat.shiftLeft 1 (Nat.log2 mask)))))) x = true
    have hb : Nat.beq mask 0 = false := by
      cases hq : Nat.beq mask 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hq) h0
    rw [hb, Bool.cond_false, tb_lor]
    by_cases hwL : w = Nat.log2 mask
    · subst hwL; rw [hx]; rfl
    · have hL : Nat.log2 mask < f + 1 := (Nat.log2_lt h0).mpr hm
      have hm' : mask < 2 ^ (Nat.log2 mask + 1) := Nat.lt_log2_self
      have hlt0 : Nat.xor mask (Nat.shiftLeft 1 (Nat.log2 mask)) < 2 ^ (Nat.log2 mask) := by
        refine lt_of_tb_false (Nat.log2 mask) fun k hk => ?_
        rw [tb_xor, tb_one_shiftLeft]
        rcases Nat.eq_or_lt_of_le hk with e | e
        · subst e
          rw [tb_eq, Nat.testBit_log2 h0]
          simp
        · have hk' : tb mask k = false := by
            rw [tb_eq]
            exact Nat.testBit_lt_two_pow
              (lt_of_lt_of_le hm' (Nat.pow_le_pow_right Nat.zero_lt_two e))
          rw [hk']
          simp [Nat.ne_of_lt e]
      have hlt : Nat.xor mask (Nat.shiftLeft 1 (Nat.log2 mask)) < 2 ^ f :=
        lt_of_lt_of_le hlt0 (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
      have hw' : tb (Nat.xor mask (Nat.shiftLeft 1 (Nat.log2 mask))) w = true := by
        rw [tb_xor, tb_one_shiftLeft, hw]
        simp [Ne.symm hwL]
      rw [ih _ hlt w x hw' hx]
      simp

/-- A vertex within distance two of `u` lies in `ball2 u`. -/
theorem tb_ball2 {P A S : ℕ} (hI : Inv H P A S) (hc : H.Connected) {u m : Fin n}
    (h : H.dist u m ≤ 2) : tb (ball2 n P A S u) m = true := by
  have hb1 : Nat.lor (Nat.shiftLeft 1 u) (poss n P A S u) < 2 ^ n :=
    lt_of_tb_false n fun k hk => by
      rw [tb_lor, tb_one_shiftLeft, poss_lt k hk]
      simp; omega
  unfold ball2
  rw [tb_lor, tb_lor]
  rcases (show H.dist u m = 0 ∨ H.dist u m = 1 ∨ H.dist u m = 2 by omega) with e | e | e
  · have : u = m := (hc u m).dist_eq_zero_iff.mp e
    subst this
    rw [tb_one_shiftLeft]; simp
  · rw [poss_sound hI (SimpleGraph.dist_eq_one_iff_adj.mp e)]; simp
  · obtain ⟨c, hcm, hc1⟩ := exists_parent hc u (v := m) (by omega)
    have huc : H.Adj u c := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
    have hcb : tb (Nat.lor (Nat.shiftLeft 1 u) (poss n P A S u)) c = true := by
      rw [tb_lor, poss_sound hI huc]; simp
    rw [tb_unionPoss n _ hb1 c m hcb (poss_sound hI hcm)]
    simp

/-- In a connected graph, two vertices at distance at most four have a common vertex within
distance two of both. -/
theorem exists_mid (hc : H.Connected) {u v : Fin n} (h : H.dist u v ≤ 4) :
    ∃ m, H.dist u m ≤ 2 ∧ H.dist v m ≤ 2 := by
  by_cases h2 : H.dist u v ≤ 2
  · exact ⟨v, h2, by simp⟩
  obtain ⟨v1, h1v, e1⟩ := exists_parent hc u (v := v) (by omega)
  have d1 : H.dist v v1 ≤ 1 := by
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr h1v.symm]
  by_cases h3 : H.dist u v1 ≤ 2
  · exact ⟨v1, h3, by omega⟩
  obtain ⟨v2, h2v, e2⟩ := exists_parent hc u (v := v1) (by omega)
  refine ⟨v2, by omega, ?_⟩
  have t := hc.dist_triangle (u := v) (v := v1) (w := v2)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr h2v.symm] at t
  omega

theorem Inv.addPair_pos {P A S : ℕ} (hI : Inv H P A S) {i j : Fin n} (h : H.Adj i j) :
    Inv H (addPair n P i j) A S where
  pos a b hab := by
    rw [pb_addPair P i.isLt j.isLt a.isLt b.isLt] at hab
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff] at hab
    rcases hab with (hab | ⟨e1, e2⟩) | ⟨e1, e2⟩
    · exact hI.pos a b hab
    · rwa [← Fin.ext e1, ← Fin.ext e2]
    · rw [← Fin.ext e1, ← Fin.ext e2]; exact h.symm
  neg := hI.neg
  symm a b hab := by
    rw [pb_addPair P i.isLt j.isLt a.isLt b.isLt] at hab
    rw [pb_addPair P i.isLt j.isLt b.isLt a.isLt]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff] at hab ⊢
    rcases hab with (hab | ⟨e1, e2⟩) | ⟨e1, e2⟩
    · exact Or.inl (Or.inl (hI.symm a b hab))
    · exact Or.inr ⟨e2, e1⟩
    · exact Or.inl (Or.inr ⟨e2, e1⟩)
  sat u w hu huw := by
    rw [pb_addPair P i.isLt j.isLt u.isLt w.isLt, hI.sat u w hu huw]
    rfl

theorem Inv.addPair_neg {P A S : ℕ} (hI : Inv H P A S) {i j : Fin n} (h : ¬H.Adj i j) :
    Inv H P (addPair n A i j) S where
  pos := hI.pos
  neg a b hab := by
    rw [pb_addPair A i.isLt j.isLt a.isLt b.isLt] at hab
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff] at hab
    rcases hab with (hab | ⟨e1, e2⟩) | ⟨e1, e2⟩
    · exact hI.neg a b hab
    · rwa [← Fin.ext e1, ← Fin.ext e2]
    · rw [← Fin.ext e1, ← Fin.ext e2]; exact fun e => h e.symm
  symm := hI.symm
  sat := hI.sat

/-- A vertex with `deg u` distinct listed `P`-neighbours is saturated. -/
theorem Inv.sat_of {ex : List (ℕ × ℕ)} [DecidableRel H.Adj] (hC : IsCompletion ex H) {P A S : ℕ}
    (hI : Inv H P A S) {u : Fin n} {l : List ℕ} (hlt : ∀ a ∈ l, a < n) (hnd : l.Nodup)
    (hnb : ∀ a ∈ l, pb n P u a = true) (hlen : l.length = degOf ex u) :
    Inv H P A (Nat.lor S (Nat.shiftLeft 1 u)) where
  pos := hI.pos
  neg := hI.neg
  symm := hI.symm
  sat v w hv hvw := by
    rw [tb_lor, tb_one_shiftLeft, Bool.or_eq_true, decide_eq_true_iff] at hv
    rcases hv with hv | hv
    · exact hI.sat v w hv hvw
    · have hvu : v = u := Fin.ext hv.symm
      subst hvu
      have hsub : finsetOf n l ⊆ H.neighborFinset v := by
        intro x hx
        simp only [finsetOf, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [mem_neighborFinset]
        exact hI.pos v x (hnb x hx)
      have hcard : (H.neighborFinset v).card ≤ (finsetOf n l).card := by
        rw [card_neighborFinset_eq_degree, hC.degree v, card_finsetOf_eq n hlt hnd, hlen]
      have heq := Finset.eq_of_subset_of_card_le hsub hcard
      have hw : w ∈ finsetOf n l := by rw [heq, mem_neighborFinset]; exact hvw
      simp only [finsetOf, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact hnb w hw

end Sound

/-- **Soundness of the checker.** If the states of `R` are refuted and `c` checks from the state
`(P, A, S)`, that state is refuted. -/
theorem check_sound {n : ℕ} {R : List (ℕ × ℕ × ℕ)} {ex : List (ℕ × ℕ)}
    (hR : ∀ st ∈ R, Refuted n ex st) :
    ∀ (c : Cert) (P A S : ℕ), check n R ex c P A S = true → Refuted n ex (P, A, S) := by
  intro c
  induction c with
  | split i j y z ihy ihz =>
    intro P A S hc H _ hC hI
    rw [check_split] at hc
    simp only [Bool.and_eq_true, Nat.blt_eq] at hc
    obtain ⟨⟨hi, hj⟩, hy, hz⟩ := hc
    by_cases hij : H.Adj ⟨i, hi⟩ ⟨j, hj⟩
    · exact ihy _ _ _ hy H hC (hI.addPair_pos hij)
    · exact ihz _ _ _ hz H hC (hI.addPair_neg hij)
  | sat u l c ih =>
    intro P A S hc H _ hC hI
    rw [check_sat] at hc
    simp only [Bool.and_eq_true, Nat.blt_eq, allLt_iff, nodupB_iff, allNbr_iff,
      Nat.beq_eq, lenB_eq] at hc
    obtain ⟨⟨hu, ⟨hlt, hnd⟩, hnb, hlen⟩, hnext⟩ := hc
    exact ih _ _ _ hnext H hC (hI.sat_of (u := ⟨u, hu⟩) hC hlt hnd hnb hlen)
  | cyc4 a b c d =>
    intro P A S hc H _ hC hI
    rw [check_cyc4] at hc
    simp only [Bool.and_eq_true, allLt_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Bool.not_eq_true', beq_false_iff] at hc
    obtain ⟨⟨ha, hb, hc', hd⟩, ⟨⟨hab, hbc⟩, hcd, hda⟩, hac, hbd⟩ := hc
    refine hC.no4 (hasCycleOfLength_four (a := (⟨a, ha⟩ : Fin n)) (b := ⟨b, hb⟩)
      (c := ⟨c, hc'⟩) (d := ⟨d, hd⟩) (hI.pos _ _ hab) (hI.pos _ _ hbc) (hI.pos _ _ hcd)
      (hI.pos _ _ hda) ?_ ?_)
    · exact fun e => hac (Fin.val_eq_of_eq e)
    · exact fun e => hbd (Fin.val_eq_of_eq e)
  | cyc8 a b c d e f g h =>
    intro P A S hc H _ hC hI
    rw [check_cyc8] at hc
    simp only [Bool.and_eq_true, allLt_iff, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, nodupB_iff] at hc
    obtain ⟨⟨ha, hb, hc', hd, he, hf, hg, hh⟩, ⟨⟨⟨hab, hbc⟩, hcd, hde⟩, ⟨hef, hfg⟩, hgh, hha⟩,
      hnd⟩ := hc
    refine hC.no8 (hasCycleOfLength_eight (v₀ := (⟨a, ha⟩ : Fin n)) (v₁ := ⟨b, hb⟩)
      (v₂ := ⟨c, hc'⟩) (v₃ := ⟨d, hd⟩) (v₄ := ⟨e, he⟩) (v₅ := ⟨f, hf⟩) (v₆ := ⟨g, hg⟩)
      (v₇ := ⟨h, hh⟩) (hI.pos _ _ hab) (hI.pos _ _ hbc) (hI.pos _ _ hcd) (hI.pos _ _ hde)
      (hI.pos _ _ hef) (hI.pos _ _ hfg) (hI.pos _ _ hgh) (hI.pos _ _ hha) ?_)
    exact List.Nodup.of_map Fin.val hnd
  | deg u l =>
    intro P A S hc H _ hC hI
    rw [check_deg] at hc
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, lenB_eq] at hc
    obtain ⟨hu, hz, hlen⟩ := hc
    have hsub : H.neighborFinset ⟨u, hu⟩ ⊆ finsetOf n l := by
      intro w hw
      rw [mem_neighborFinset] at hw
      have hp := poss_sound hI hw
      have h0 : tb (Nat.land (poss n P A S u) (Nat.xor (fullM n) (listMask l))) w = false := by
        rw [hz, tb_zero]
      rw [tb_land, tb_xor, tb_fullM, hp] at h0
      simp only [finsetOf, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← tb_listMask]
      simpa [w.isLt] using h0
    have := (Finset.card_le_card hsub).trans (card_finsetOf_le n l)
    rw [card_neighborFinset_eq_degree, hC.degree, Fin.val_mk] at this
    omega
  | far u v =>
    intro P A S hc H _ hC hI
    rw [check_far] at hc
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hc
    obtain ⟨⟨hu, hv⟩, hz⟩ := hc
    obtain ⟨m, hum, hvm⟩ := exists_mid hC.diam.1 (hC.diam.2 ⟨u, hu⟩ ⟨v, hv⟩)
    have h1 := tb_ball2 hI hC.diam.1 hum
    have h2 := tb_ball2 hI hC.diam.1 hvm
    have h0 : tb (Nat.land (ball2 n P A S u) (ball2 n P A S v)) m = false := by
      rw [hz, tb_zero]
    rw [tb_land, h1, h2] at h0
    simp at h0
  | hole k =>
    intro P A S hc
    rw [check_hole] at hc
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, lenR_eq] at hc
    obtain ⟨hk, h1, h2, h3⟩ := hc
    have hmem := nth_mem R k hk
    have : ((P, A, S) : ℕ × ℕ × ℕ) = nth R k := by
      rw [h1, h2, h3]
    rw [this]
    exact hR _ hmem

theorem refuted_nil {n : ℕ} {ex : List (ℕ × ℕ)} :
    ∀ st ∈ ([] : List (ℕ × ℕ × ℕ)), Refuted n ex st := by
  simp

theorem refuted_cons {n : ℕ} {ex : List (ℕ × ℕ)} {st : ℕ × ℕ × ℕ} {R : List (ℕ × ℕ × ℕ)}
    (h : Refuted n ex st) (hR : ∀ s ∈ R, Refuted n ex s) : ∀ s ∈ st :: R, Refuted n ex s := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact h
  · exact hR s hs

/-! ### Charts

A *chart* is a list `E` of known edges and a list `cl` of *closed* vertices, whose
neighbourhoods are known. Its initial state for a pair `p, q` of non-adjacent vertices is
`init n E cl p q`: `P` holds `E`, `A` holds the pair `{p, q}` and `S` holds `cl`. -/

/-- The pair mask of the edges in `E`. -/
noncomputable def edgesMask (n : ℕ) (E : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun e _ ih => addPair n ih e.1 e.2) E

/-- The initial state of the chart `(E, cl)` for the non-adjacent pair `p, q`. -/
noncomputable def init (n : ℕ) (E : List (ℕ × ℕ)) (cl : List ℕ) (p q : ℕ) : ℕ × ℕ × ℕ :=
  (edgesMask n E, addPair n 0 p q, listMask cl)

theorem pb_zero (n i j : ℕ) : pb n 0 i j = false := tb_zero _

theorem pb_edgesMask {n : ℕ} {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) {i j : ℕ}
    (hi : i < n) (hj : j < n) :
    pb n (edgesMask n E) i j = true ↔ (i, j) ∈ E ∨ (j, i) ∈ E := by
  induction E with
  | nil => simp [edgesMask, pb_zero]
  | cons e r ih =>
    have he := hE e List.mem_cons_self
    have hr : ∀ e ∈ r, e.1 < n ∧ e.2 < n := fun e' h' => hE e' (List.mem_cons_of_mem e h')
    change pb n (addPair n (edgesMask n r) e.1 e.2) i j = true ↔ _
    rw [pb_addPair _ he.1 he.2 hi hj]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, ih hr, List.mem_cons]
    obtain ⟨a, b⟩ := e
    simp only [Prod.mk.injEq]
    constructor
    · rintro (((h | h) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rintro ((⟨rfl, rfl⟩ | h) | (⟨rfl, rfl⟩ | h))
      · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl (Or.inl (Or.inr h))

/-- An injective homomorphism carries cycles to cycles of the same length. -/
theorem _root_.MathProofs.ErdosGyarfas.DiameterFour.HasCycleOfLength.of_injective {V W : Type*}
    {G : SimpleGraph V} {G' : SimpleGraph W} {k : ℕ} (h : HasCycleOfLength G k) (f : G →g G')
    (hf : Function.Injective f) : HasCycleOfLength G' k := by
  obtain ⟨u, c, hc, hl⟩ := h
  exact ⟨f u, c.map f, hc.map hf, by simp [hl]⟩

/-- Distances in `G.comap e` are at most those in `G`. -/
theorem dist_comap_le {V W : Type*} {G : SimpleGraph V} (e : W ≃ V) (hc : G.Connected)
    (i j : W) : (G.comap e).dist i j ≤ G.dist (e i) (e j) := by
  obtain ⟨p, hp⟩ := (hc (e i) (e j)).exists_walk_length_eq_dist
  let φ := (Iso.comap e G).symm
  have hi : φ (e i) = i := by simp [φ]
  have hj : φ (e j) = j := by simp [φ]
  calc (G.comap e).dist i j ≤ ((p.map φ.toHom).copy hi hj).length := SimpleGraph.dist_le _
    _ = p.length := by simp
    _ = G.dist (e i) (e j) := hp

/-- **Transfer.** A graph labelled by `e : Fin n ≃ V`, with degrees `degOf ex`, no `C₄`, no `C₈`
and diameter at most four, gives the completion `G.comap e`. -/
theorem isCompletion_comap {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (e : Fin n ≃ V) {ex : List (ℕ × ℕ)} (hdeg : ∀ u : Fin n, G.degree (e u) = degOf ex u)
    (no4 : ¬HasCycleOfLength G 4) (no8 : ¬HasCycleOfLength G 8) (hdiam : DiamLE G 4) :
    IsCompletion ex (G.comap e) where
  degree u := by
    rw [← hdeg u]
    exact ((Iso.comap e G).degree_eq u).symm
  no4 h := no4 (h.of_injective (Iso.comap e G).toHom (Iso.comap e G).injective)
  no8 h := no8 (h.of_injective (Iso.comap e G).toHom (Iso.comap e G).injective)
  diam := ⟨(Iso.comap e G).connected_iff.mpr hdiam.1,
    fun i j => (dist_comap_le e hdiam.1 i j).trans (hdiam.2 _ _)⟩

/-- **Realization.** Let `e : Fin n ≃ V` label `G` so that the edges of `E` are edges of `G`,
the neighbours of the closed vertices are given by `E`, and `p, q` are not adjacent. If `G` has
the degrees `degOf ex`, no `C₄`, no `C₈` and diameter at most four, then the initial state of
the chart is not refuted. -/
theorem false_of_chart {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (e : Fin n ≃ V) {E : List (ℕ × ℕ)} {cl : List ℕ} {ex : List (ℕ × ℕ)} {p q : Fin n}
    (hErange : ∀ x ∈ E, x.1 < n ∧ x.2 < n)
    (hE : ∀ i j : Fin n, (i.val, j.val) ∈ E → G.Adj (e i) (e j))
    (hCl : ∀ u w : Fin n, u.val ∈ cl → G.Adj (e u) (e w) →
      (u.val, w.val) ∈ E ∨ (w.val, u.val) ∈ E)
    (hpq : ¬G.Adj (e p) (e q)) (hdeg : ∀ u : Fin n, G.degree (e u) = degOf ex u)
    (no4 : ¬HasCycleOfLength G 4) (no8 : ¬HasCycleOfLength G 8) (hdiam : DiamLE G 4)
    (href : Refuted n ex (init n E cl p q)) : False := by
  refine href (G.comap e) (isCompletion_comap e hdeg no4 no8 hdiam) ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    change pb n (edgesMask n E) i j = true at hij
    rw [pb_edgesMask hErange i.isLt j.isLt] at hij
    rcases hij with h | h
    · exact hE i j h
    · exact (hE j i h).symm
  · intro i j hij
    change pb n (addPair n 0 p q) i j = true at hij
    rw [pb_addPair 0 p.isLt q.isLt i.isLt j.isLt, pb_zero] at hij
    simp only [Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff] at hij
    rcases hij with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [← Fin.ext e1, ← Fin.ext e2]; exact hpq
    · rw [← Fin.ext e1, ← Fin.ext e2]; exact fun h => hpq h.symm
  · intro i j hij
    change pb n (edgesMask n E) i j = true at hij
    change pb n (edgesMask n E) j i = true
    rw [pb_edgesMask hErange i.isLt j.isLt] at hij
    rw [pb_edgesMask hErange j.isLt i.isLt]
    exact hij.symm
  · intro u w hu huw
    change tb (listMask cl) u = true at hu
    rw [tb_listMask] at hu
    change pb n (edgesMask n E) u w = true
    rw [pb_edgesMask hErange u.isLt w.isLt]
    exact hCl u w hu huw

theorem degOf_nil (u : ℕ) : degOf [] u = 3 := rfl

theorem degOf_cons (e : ℕ × ℕ) (ex : List (ℕ × ℕ)) (u : ℕ) :
    degOf (e :: ex) u = cond (Nat.beq u e.1) e.2 (degOf ex u) := rfl

/-- The degrees of a chart with one hub `p` of degree `D`. -/
theorem degOf_one (p D u : ℕ) : degOf [(p, D)] u = if u = p then D else 3 := by
  rw [degOf_cons, degOf_nil]
  cases h1 : Nat.beq u p
  · rw [beq_false_iff] at h1
    simp [h1]
  · rw [Nat.beq_eq] at h1
    simp [h1]

/-- The vertices whose degree target a certificate mentions: those of its `sat` and `deg`
nodes. -/
def mentions : Cert → ℕ → Bool
  | .split _ _ y z, u => mentions y u || mentions z u
  | .sat v _ c, u => Nat.beq v u || mentions c u
  | .cyc4 _ _ _ _, _ => false
  | .cyc8 _ _ _ _ _ _ _ _, _ => false
  | .deg v _, u => Nat.beq v u
  | .far _ _, _ => false
  | .hole _, _ => false

/-- The checker reads the degree targets only at the vertices the certificate mentions. -/
theorem check_ex_congr (n : ℕ) (c : Cert) {R : List (ℕ × ℕ × ℕ)} {ex ex' : List (ℕ × ℕ)}
    (h : ∀ u, mentions c u = true → degOf ex u = degOf ex' u) (P A S : ℕ) :
    check n R ex c P A S = check n R ex' c P A S := by
  induction c generalizing P A S with
  | split i j y z ih1 ih2 =>
    have h1 := ih1 (fun u hu => h u (by simp [mentions, hu])) (addPair n P i j) A S
    have h2 := ih2 (fun u hu => h u (by simp [mentions, hu])) P (addPair n A i j) S
    simp only [check_split, h1, h2]
  | sat v l c ih =>
    have h1 := ih (fun u hu => h u (by simp [mentions, hu])) P A (Nat.lor S (Nat.shiftLeft 1 v))
    simp only [check_sat, h v (by simp [mentions]), h1]
  | cyc4 a b c d => rfl
  | cyc8 a b c d e f g h8 => rfl
  | deg v l =>
    simp only [check_deg, h v (by simp [mentions])]
  | far u v => rfl
  | hole k => rfl

/-- **Degree independence.** A certificate that never mentions `p` checks a state in the same
way whatever the degree target at `p` is: here `D` or `D'`, every other target being `3`. -/
theorem check_hub_degree {n : ℕ} {c : Cert} {p D D' : ℕ} {R : List (ℕ × ℕ × ℕ)} (P A S : ℕ)
    (hm : mentions c p = false) (h : check n R [(p, D)] c P A S = true) :
    check n R [(p, D')] c P A S = true := by
  refine (check_ex_congr n c (fun u hu => ?_) P A S).trans h
  have hup : u ≠ p := by
    intro e
    rw [e] at hu
    rw [hm] at hu
    exact Bool.noConfusion hu
  simp only [degOf_one, hup, ite_false]

/-- **Universal degree independence.** A certificate checked against all-cubic targets (`ex = []`)
that mentions no vertex listed in `ex` checks identically for `ex`. -/
theorem check_ex_of_nil {n : ℕ} {c : Cert} {ex : List (ℕ × ℕ)} {R : List (ℕ × ℕ × ℕ)}
    (P A S : ℕ) (hm : ∀ e ∈ ex, mentions c e.1 = false)
    (h : check n R [] c P A S = true) :
    check n R ex c P A S = true := by
  refine (check_ex_congr n c (fun u hu => ?_) P A S).trans h
  induction ex with
  | nil => rfl
  | cons e r ih =>
    rw [degOf_cons]
    have hne : u ≠ e.1 := by
      intro heq
      rw [heq, hm e List.mem_cons_self] at hu
      exact Bool.noConfusion hu
    rw [beq_false_iff.mpr hne, Bool.cond_false]
    exact ih (fun e' he' => hm e' (List.mem_cons_of_mem e he'))

/-- **Single-hub degree independence from an all-cubic check.** A certificate checked with `ex = []`
that does not mention `p` checks for `[(p, D)]` for every `D`. -/
theorem check_one_of_nil {n : ℕ} {c : Cert} {p D : ℕ} {R : List (ℕ × ℕ × ℕ)} (P A S : ℕ)
    (hm : mentions c p = false) (h : check n R [] c P A S = true) :
    check n R [(p, D)] c P A S = true :=
  check_ex_of_nil P A S (by simpa using hm) h

/-- **Two-hub degree independence from an all-cubic check.** A certificate checked with `ex = []`
that mentions neither `p` nor `q` checks for `[(p, D₁), (q, D₂)]` for every `D₁, D₂`. -/
theorem check_two_of_nil {n : ℕ} {c : Cert} {p q D₁ D₂ : ℕ} {R : List (ℕ × ℕ × ℕ)} (P A S : ℕ)
    (hmp : mentions c p = false) (hmq : mentions c q = false)
    (h : check n R [] c P A S = true) :
    check n R [(p, D₁), (q, D₂)] c P A S = true :=
  check_ex_of_nil P A S (by simp [hmp, hmq]) h

/-- **Fixed-first, arbitrary-second degree independence.** A certificate checked for `[(p, D₁)]`
that does not mention `q` checks identically for `[(p, D₁), (q, D₂)]` for every `D₂`. -/
theorem check_add_second {n : ℕ} {c : Cert} {p q D₁ D₂ : ℕ} {R : List (ℕ × ℕ × ℕ)} (P A S : ℕ)
    (hmq : mentions c q = false) (h : check n R [(p, D₁)] c P A S = true) :
    check n R [(p, D₁), (q, D₂)] c P A S = true := by
  refine (check_ex_congr n c (fun u hu => ?_) P A S).trans h
  rw [degOf_cons, degOf_cons, degOf_cons, degOf_nil]
  have huq : u ≠ q := by
    intro heq
    rw [heq, hmq] at hu
    exact Bool.noConfusion hu
  rw [beq_false_iff.mpr huq, Bool.cond_false]

/-- The degrees of a chart with two hubs `p, q` of degrees `D₁, D₂`. -/
theorem degOf_two_gen (p q D₁ D₂ u : ℕ) (hpq : p ≠ q) :
    degOf [(p, D₁), (q, D₂)] u = if u = p then D₁ else if u = q then D₂ else 3 := by
  rw [degOf_cons, degOf_cons, degOf_nil]
  cases h1 : Nat.beq u p <;> cases h2 : Nat.beq u q <;>
    simp only [Bool.cond_false, Bool.cond_true]
  · rw [beq_false_iff] at h1 h2; simp [h1, h2]
  · rw [beq_false_iff] at h1; rw [Nat.beq_eq] at h2; subst h2; simp [hpq.symm]
  · rw [Nat.beq_eq] at h1; simp [h1]
  · rw [Nat.beq_eq] at h1 h2; exact absurd (h1.symm.trans h2) hpq

/-- The degrees of a chart with two hubs `p, q` of degree four. -/
theorem degOf_two (p q u : ℕ) : degOf [(p, 4), (q, 4)] u = if u = p ∨ u = q then 4 else 3 := by
  rw [degOf_cons, degOf_cons, degOf_nil]
  cases h1 : Nat.beq u p <;> cases h2 : Nat.beq u q
  · rw [beq_false_iff] at h1 h2
    simp [h1, h2]
  · rw [Nat.beq_eq] at h2
    simp [h2]
  · rw [Nat.beq_eq] at h1
    simp [h1]
  · rw [Nat.beq_eq] at h1
    simp [h1]

/-- **Labellings.** Let `g : ℕ → V` label the vertices of a graph of diameter at most four from
the root `g 0`. If every neighbour of a closed label's vertex is the vertex of one of its chart
neighbours (`hCl`), every label outside `cl` is at distance at least four from the root (`hfar`)
and `V` has `n` elements, then `g` is a bijection from the labels `0, …, n - 1` onto `V`: every
vertex is reached from the root through closed labels. -/
theorem bijective_of_labelling {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ} (g : ℕ → V)
    {E : List (ℕ × ℕ)} {cl : List ℕ} (hErange : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w → ∃ j, ((i, j) ∈ E ∨ (j, i) ∈ E) ∧ w = g j)
    (hfar : ∀ i < n, i ∉ cl → 4 ≤ G.dist (g 0) (g i)) (hn : 0 < n) (hdiam : DiamLE G 4)
    (hcard : Fintype.card V = n) : Function.Bijective (fun i : Fin n => g i) := by
  have surj : ∀ d v, G.dist (g 0) v = d → ∃ i < n, g i = v := by
    intro d
    induction d with
    | zero =>
      intro v hv
      exact ⟨0, hn, (hdiam.1.dist_eq_zero_iff.mp hv)⟩
    | succ d ih =>
      intro v hv
      obtain ⟨u, huv, hu⟩ := exists_parent hdiam.1 (g 0) (by omega : 0 < G.dist (g 0) v)
      obtain ⟨i, hi, rfl⟩ := ih u (by omega)
      have hle := hdiam.2 (g 0) v
      have hicl : i ∈ cl := by
        by_contra hni
        have := hfar i hi hni
        omega
      obtain ⟨j, hj, rfl⟩ := hCl i hicl v huv
      refine ⟨j, ?_, rfl⟩
      rcases hj with hj | hj
      · exact (hErange _ hj).2
      · exact (hErange _ hj).1
  have hs : Function.Surjective (fun i : Fin n => g i) := fun v => by
    obtain ⟨i, hi, rfl⟩ := surj _ v rfl
    exact ⟨⟨i, hi⟩, rfl⟩
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hs, by simp [hcard]⟩

/-- **Charts from labellings.** A labelling `g` as in `bijective_of_labelling` that maps the
chart's edges to edges, with the degrees `degOf ex` and non-adjacent `g p, g q`, refutes nothing:
if `G` has no `C₄`, no `C₈` and diameter at most four, the initial state of the chart for
`p, q` is not refuted. -/
theorem false_of_labelling {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (g : ℕ → V) {E : List (ℕ × ℕ)} {cl : List ℕ} {ex : List (ℕ × ℕ)} {p q : ℕ}
    (hErange : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (hE : ∀ e ∈ E, G.Adj (g e.1) (g e.2))
    (hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w → ∃ j, ((i, j) ∈ E ∨ (j, i) ∈ E) ∧ w = g j)
    (hfar : ∀ i < n, i ∉ cl → 4 ≤ G.dist (g 0) (g i)) (hn : 0 < n) (hcard : Fintype.card V = n)
    (hp : p < n) (hq : q < n) (hpq : ¬G.Adj (g p) (g q))
    (hdeg : ∀ i < n, G.degree (g i) = degOf ex i)
    (no4 : ¬HasCycleOfLength G 4) (no8 : ¬HasCycleOfLength G 8) (hdiam : DiamLE G 4)
    (href : Refuted n ex (init n E cl p q)) : False := by
  have hb := bijective_of_labelling g hErange hCl hfar hn hdiam hcard
  refine false_of_chart (p := ⟨p, hp⟩) (q := ⟨q, hq⟩) (Equiv.ofBijective _ hb) hErange
    (fun i j h => hE (i.val, j.val) h) (fun u w hu huw => ?_) hpq (fun u => hdeg u u.isLt)
    no4 no8 hdiam href
  obtain ⟨j, hj, hw⟩ := hCl u hu _ huw
  have hjn : j < n := by
    rcases hj with hj | hj
    · exact (hErange _ hj).2
    · exact (hErange _ hj).1
  have : w = ⟨j, hjn⟩ := hb.1 hw
  subst this
  exact hj

end MathProofs.ErdosGyarfas.DiameterFour.Completion
