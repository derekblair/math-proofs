import MathProofs.DyadicRank.Traversal
import MathProofs.DyadicRank.Contraction
import MathProofs.DyadicRank.Bits

/-! The leaf contraction of `StoredCount` as a computation that counts its own
ring operations. A tallied value pairs a ring element with the number of ring
operations spent on it. A loop over tallied terms charges one addition or one
multiplication per step after the first, and a stored value costs nothing.

The traversal of `count` is run on tallied values. At the leaves and on the
small cross blocks every entry is reconstructed from its strips and nothing is
shared, so the tally is the cost of the written expression. A cross block of
one strip is evaluated as the products of its two weighted columns. A large
cross block of several strips is evaluated in three stages: the weighted
features are formed once on each shore, the two moment tables are formed from
them, and the two tables are paired. Each stage reads the results of the
earlier stages as stored values and is tallied on its own. An empty vertex list
returns the constant zero.

The value of the tallied traversal `countT` is `count`. With every strip of
width at most `R ≥ 1`, the operations of a cross block on shores of total size
`S` are at most `(10p+20) S R^p` for `p` paths, and the whole traversal on `S`
vertices at depth `d` takes at most `S (p+3+d(2(10p+20)R^p+3))` operations, the
natural-number form of `traversalRate d p R 3`, the rate at the schoolbook
exponent. Charged at the column price of one ring operation modulo a prime
at most `2^b`, the traversal takes at most that many times `2(b+1)(2b+1)`
full-adder cells. Selection between regimes, memory, addresses and control
are not counted. -/
noncomputable section
namespace DyadicRank.Hier
open Finset

variable {V K : Type}

/-- A ring value with the number of ring operations spent on it. -/
@[ext] structure Tallied (K : Type) where
  val : K
  ops : ℕ

section
variable [CommRing K]

/-- One addition. -/
def addT (x y : Tallied K) : Tallied K := ⟨x.val + y.val, x.ops + y.ops + 1⟩

/-- One multiplication. -/
def mulT (x y : Tallied K) : Tallied K := ⟨x.val * y.val, x.ops + y.ops + 1⟩

/-- A loop accumulating the tallied terms over `s`: one addition per term
after the first, and nothing on an empty `s`. -/
def sumT {ι : Type} (s : Finset ι) (f : ι → Tallied K) : Tallied K :=
  ⟨∑ x ∈ s, (f x).val, (∑ x ∈ s, (f x).ops) + (s.card - 1)⟩

/-- A loop multiplying the tallied terms of `l` in order. -/
def prodT (l : List (Tallied K)) : Tallied K :=
  ⟨(l.map Tallied.val).prod, (l.map Tallied.ops).sum + (l.length - 1)⟩

/-- The product of stored values: one multiplication per value after the
first. -/
def prodOf (l : List K) : Tallied K := ⟨l.prod, l.length - 1⟩

theorem sumT_val {ι : Type} (s : Finset ι) (f : ι → Tallied K) :
    (sumT s f).val = ∑ x ∈ s, (f x).val := rfl

theorem sumT_ops {ι : Type} (s : Finset ι) (f : ι → Tallied K) :
    (sumT s f).ops = (∑ x ∈ s, (f x).ops) + (s.card - 1) := rfl

theorem addT_ops (x y : Tallied K) : (addT x y).ops = x.ops + y.ops + 1 := rfl

theorem mulT_ops (x y : Tallied K) : (mulT x y).ops = x.ops + y.ops + 1 := rfl

theorem sumT_sumT_ops {ι κ : Type} (s : Finset ι) (t : Finset κ) (f : ι → κ → Tallied K) :
    (sumT s fun x => sumT t fun y => f x y).ops =
      (∑ x ∈ s, ∑ y ∈ t, (f x y).ops) + s.card * (t.card - 1) + (s.card - 1) := by
  simp only [sumT, Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul]

theorem sumT_pure_ops {ι : Type} (s : Finset ι) (g : ι → K) :
    (sumT s fun x => ⟨g x, 0⟩).ops = s.card - 1 := by
  simp [sumT]

theorem sumT_mul_pure_ops {ι : Type} (s : Finset ι) (g h : ι → K) :
    (sumT s fun x => mulT ⟨g x, 0⟩ ⟨h x, 0⟩).ops = s.card + (s.card - 1) := by
  simp [sumT, mulT, Finset.sum_const]

theorem prodT_val (l : List (Tallied K)) : (prodT l).val = (l.map Tallied.val).prod := rfl

theorem prodT_ops (l : List (Tallied K)) :
    (prodT l).ops = (l.map Tallied.ops).sum + (l.length - 1) := rfl

theorem prodT_pure_ops {ι : Type} (l : List ι) (g : ι → K) :
    (prodT (l.map fun i => ⟨g i, 0⟩)).ops = l.length - 1 := by
  simp [prodT_ops, Function.comp_def]

theorem prodOf_val (l : List K) : (prodOf l).val = l.prod := rfl

theorem prodOf_ops (l : List K) : (prodOf l).ops = l.length - 1 := rfl

end

section ring
variable [CommRing K]

/-- A strip entry as a sum over its discovered length. -/
private theorem entry_sum (t : Strip V K) (x y : V) :
    entry t x y = ∑ i : Fin t.length, (t.get i).1 x * (t.get i).2 y := by
  rw [← Fin.sum_ofFn]
  simpa only [entry, List.ofFn_get, Function.comp_def] using
    congrArg List.sum (List.map_ofFn (f := t.get) (g := fun p => p.1 x * p.2 y))

/-- The entry of a strip, reconstructed: a product and an addition per term. -/
def entryT (t : Strip V K) (x y : V) : Tallied K :=
  sumT (univ : Finset (Fin t.length)) fun i => mulT ⟨(t.get i).1 x, 0⟩ ⟨(t.get i).2 y, 0⟩

theorem entryT_val (t : Strip V K) (x y : V) : (entryT t x y).val = entry t x y := by
  simp only [entryT, sumT_val, mulT, ← entry_sum]

theorem entryT_ops (t : Strip V K) (x y : V) : (entryT t x y).ops = 2 * t.length - 1 := by
  rw [entryT, sumT_mul_pure_ops, Finset.card_univ, Fintype.card_fin]
  omega

/-- The kernel of a group of strips at one pair: the product of its entries. -/
def pointT (a : Rect V K) (x y : V) : Tallied K := prodT (a.map fun t => entryT t x y)

theorem pointT_val (a : Rect V K) (x y : V) : (pointT a x y).val = point a x y := by
  simp only [pointT, prodT_val, point, List.map_map, Function.comp_def, entryT_val]

theorem pointT_ops (a : Rect V K) (x y : V) :
    (pointT a x y).ops = (a.map fun t => 2 * t.length - 1).sum + (a.length - 1) := by
  simp only [pointT, prodT_ops, List.map_map, Function.comp_def, entryT_ops, List.length_map]

theorem pointT_ops_le (a : Rect V K) (x y : V) (R : ℕ)
    (ha : ∀ t ∈ a, t.length ≤ R) : (pointT a x y).ops ≤ 2 * a.length * R + a.length := by
  rw [pointT_ops]
  have h₁ : (a.map fun t => 2 * t.length - 1).sum ≤ (a.map fun _ => 2 * R).sum :=
    List.sum_le_sum fun t ht => by have := ha t ht; omega
  have h₂ : (a.map fun _ => 2 * R).sum = a.length * (2 * R) := by
    rw [List.map_const', List.sum_replicate, Nat.nsmul_eq_mul]
  have h₃ : a.length * (2 * R) = 2 * a.length * R := by ring
  rw [h₂, h₃] at h₁
  omega

variable {I : Type}
variable [DecidableEq V]

/-- The leaf test on a shore: one term per pair, accumulated. -/
def leafT (diag : Bool) (ks : List I) (u v : V → K) (a : I → V → V → K) (s : Finset V) :
    Tallied K :=
  sumT s fun x => sumT s fun y =>
    if diag = true ∨ x ≠ y then
      mulT (mulT ⟨u x, 0⟩ ⟨v y, 0⟩) (prodT (ks.map fun i => ⟨a i x y, 0⟩))
    else ⟨0, 0⟩

theorem leafT_val (diag : Bool) (ks : List I) (u v : V → K) (a : I → V → V → K) (s : Finset V) :
    (leafT diag ks u v a s).val =
      ∑ x ∈ s, ∑ y ∈ s, if diag = true ∨ x ≠ y then
        u x * v y * (ks.map fun i => a i x y).prod else 0 := by
  simp only [leafT, sumT_val]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  split <;> simp [mulT, prodT_val, List.map_map, Function.comp_def]

theorem leafT_ops_le (diag : Bool) (ks : List I) (u v : V → K) (a : I → V → V → K) (s : Finset V) :
    (leafT diag ks u v a s).ops ≤ s.card * s.card * (ks.length + 3) := by
  rw [leafT, sumT_sumT_ops]
  have term (x y : V) :
      ((if diag = true ∨ x ≠ y then
          mulT (mulT ⟨u x, 0⟩ ⟨v y, 0⟩) (prodT (ks.map fun i => ⟨a i x y, 0⟩))
        else ⟨0, 0⟩) : Tallied K).ops ≤ ks.length + 2 := by
    split
    · simp [mulT, prodT_pure_ops]
      omega
    · simp
  have h₁ : (∑ x ∈ s, ∑ y ∈ s,
      ((if diag = true ∨ x ≠ y then
          mulT (mulT ⟨u x, 0⟩ ⟨v y, 0⟩) (prodT (ks.map fun i => ⟨a i x y, 0⟩))
        else ⟨0, 0⟩) : Tallied K).ops) ≤ s.card * s.card * (ks.length + 2) := by
    calc _ ≤ ∑ x ∈ s, ∑ y ∈ s, (ks.length + 2) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => term x y
      _ = s.card * s.card * (ks.length + 2) := by
        simp only [Finset.sum_const, Nat.nsmul_eq_mul]
        ring
  have h₂ : s.card * (s.card - 1) + (s.card - 1) ≤ s.card * s.card := by
    have e : s.card * (s.card - 1) + (s.card - 1) = (s.card - 1) * (s.card + 1) := by ring
    rw [e]
    cases s.card with
    | zero => simp
    | succ n =>
      simp
      ring_nf
      omega
  have h₃ : s.card * s.card * (ks.length + 2) + s.card * s.card =
      s.card * s.card * (ks.length + 3) := by ring
  omega

omit [DecidableEq V] in
private theorem triple_swap (s t : Finset V) {ι : Type} (I : Finset ι) (f : V → V → ι → K) :
    ∑ x ∈ s, ∑ y ∈ t, ∑ i ∈ I, f x y i = ∑ i ∈ I, ∑ x ∈ s, ∑ y ∈ t, f x y i := by
  have h1 : ∑ x ∈ s, ∑ y ∈ t, ∑ i ∈ I, f x y i =
      ∑ x ∈ s, ∑ i ∈ I, ∑ y ∈ t, f x y i := by
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
  rw [h1, Finset.sum_comm]

omit [DecidableEq V] in
/-- The sum over pairs of a product of two column sums is the sum of the
products of the two weighted columns. -/
theorem factor_sum (s t : Finset V) (u v : V → K) {ι : Type} (F G : ι → V → K) (I : Finset ι) :
    ∑ x ∈ s, ∑ y ∈ t, u x * v y * ∑ i ∈ I, F i x * G i y =
      ∑ i ∈ I, (∑ x ∈ s, u x * F i x) * (∑ y ∈ t, v y * G i y) := by
  have h : (∑ x ∈ s, ∑ y ∈ t, u x * v y * ∑ i ∈ I, F i x * G i y) =
      ∑ i ∈ I, ∑ x ∈ s, ∑ y ∈ t, u x * v y * (F i x * G i y) := by
    simp_rw [Finset.mul_sum]
    rw [triple_swap]
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- The cross block of one strip: the products of its two weighted columns,
one per feature, accumulated. -/
def factorT (u v : V → K) (w : Strip V K) (s t : Finset V) : Tallied K :=
  sumT (univ : Finset (Fin w.length)) fun i =>
    mulT (sumT s fun x => mulT ⟨u x, 0⟩ ⟨(w.get i).1 x, 0⟩)
      (sumT t fun y => mulT ⟨v y, 0⟩ ⟨(w.get i).2 y, 0⟩)

omit [DecidableEq V] in
theorem factorT_val (u v : V → K) (w : Strip V K) (s t : Finset V) :
    (factorT u v w s t).val = ∑ x ∈ s, ∑ y ∈ t, u x * v y * entry w x y := by
  simp only [factorT, sumT_val, mulT, entry_sum]
  rw [factor_sum]

omit [DecidableEq V] in
theorem factorT_ops_le (u v : V → K) (w : Strip V K) (s t : Finset V) :
    (factorT u v w s t).ops ≤ 2 * w.length * (s.card + t.card) + 2 * w.length := by
  have inner (i : Fin w.length) :
      ((mulT (sumT s fun x => mulT ⟨u x, 0⟩ ⟨(w.get i).1 x, 0⟩)
        (sumT t fun y => mulT ⟨v y, 0⟩ ⟨(w.get i).2 y, 0⟩) : Tallied K).ops) ≤
        2 * (s.card + t.card) + 1 := by
    rw [mulT_ops, sumT_mul_pure_ops, sumT_mul_pure_ops]
    have h₁ : s.card - 1 ≤ s.card := Nat.sub_le _ _
    have h₂ : t.card - 1 ≤ t.card := Nat.sub_le _ _
    omega
  have h : (∑ i : Fin w.length, ((mulT (sumT s fun x => mulT ⟨u x, 0⟩ ⟨(w.get i).1 x, 0⟩)
        (sumT t fun y => mulT ⟨v y, 0⟩ ⟨(w.get i).2 y, 0⟩) : Tallied K).ops)) ≤
        (2 * (s.card + t.card) + 1) * w.length := by
    calc _ ≤ ∑ i : Fin w.length, (2 * (s.card + t.card) + 1) := sum_le_sum fun i _ => inner i
      _ = (2 * (s.card + t.card) + 1) * w.length := by
        simp only [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        ring
  rw [factorT, sumT_ops, Finset.card_univ, Fintype.card_fin]
  rw [show (2 * (s.card + t.card) + 1) * w.length =
      2 * w.length * (s.card + t.card) + w.length from by ring] at h
  have h₁ : w.length - 1 ≤ w.length := Nat.sub_le _ _
  omega

/-- The small cross block: every entry reconstructed at every pair. -/
def directT (u v : V → K) (a : Rect V K) (s t : Finset V) : Tallied K :=
  sumT s fun x => sumT t fun y => mulT (mulT ⟨u x, 0⟩ ⟨v y, 0⟩) (pointT a x y)

omit [DecidableEq V] in
theorem directT_val (u v : V → K) (a : Rect V K) (s t : Finset V) :
    (directT u v a s t).val = ∑ x ∈ s, ∑ y ∈ t, u x * v y * point a x y := by
  simp only [directT, sumT_val, mulT, pointT_val]

omit [DecidableEq V] in
/-- The operations of the small cross block: `2|w| - 1` per strip `w` and pair,
at most `p + 2` more per pair for `p` strips, one accumulation per pair after the
first in its row and one per row after the first. -/
theorem directT_ops_le (u v : V → K) (a : Rect V K) (s t : Finset V) :
    (directT u v a s t).ops ≤
      s.card * t.card * ((a.map fun w => 2 * w.length - 1).sum + a.length + 2) +
        s.card * (t.card - 1) + s.card := by
  rw [directT, sumT_sumT_ops]
  have term (x y : V) :
      ((mulT (mulT ⟨u x, 0⟩ ⟨v y, 0⟩) (pointT a x y) : Tallied K).ops) ≤
        (a.map fun w => 2 * w.length - 1).sum + a.length + 2 := by
    simp only [mulT_ops, mulT_ops, pointT_ops]
    omega
  have h : (∑ x ∈ s, ∑ y ∈ t, ((mulT (mulT ⟨u x, 0⟩ ⟨v y, 0⟩) (pointT a x y) : Tallied K).ops)) ≤
      s.card * t.card * ((a.map fun w => 2 * w.length - 1).sum + a.length + 2) := by
    calc _ ≤ ∑ x ∈ s, ∑ y ∈ t, ((a.map fun w => 2 * w.length - 1).sum + a.length + 2) :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => term x y
      _ = _ := by
        simp only [Finset.sum_const, Nat.nsmul_eq_mul]
        ring
  have hs : s.card - 1 ≤ s.card := Nat.sub_le _ _
  omega

/-- A feature of a group: the product of the stored components selected by an
index of the group. -/
def featureT (φ : (V → K) × (V → K) → V → K) (a : Rect V K) (x : V) (j : Index a) : Tallied K :=
  prodOf (List.ofFn fun m : Fin a.length => φ ((a.get m).get (j m)) x)

omit [DecidableEq V] in
theorem featureT_val (φ : (V → K) × (V → K) → V → K) (a : Rect V K) (x : V) (j : Index a) :
    (featureT φ a x j).val = ∏ m, φ ((a.get m).get (j m)) x := by
  rw [featureT, prodOf_val, List.prod_ofFn]

omit [DecidableEq V] in
theorem featureT_ops (φ : (V → K) × (V → K) → V → K) (a : Rect V K) (x : V) (j : Index a) :
    (featureT φ a x j).ops = a.length - 1 := by
  rw [featureT, prodOf_ops, List.length_ofFn]

/-- A weighted feature. -/
def weightedT (φ : (V → K) × (V → K) → V → K) (a : Rect V K) (z : V → K) (x : V) (j : Index a) :
    Tallied K := mulT ⟨z x, 0⟩ (featureT φ a x j)

omit [DecidableEq V] in
theorem weightedT_val (φ : (V → K) × (V → K) → V → K) (a : Rect V K) (z : V → K) (x : V)
    (j : Index a) : (weightedT φ a z x j).val = z x * ∏ m, φ ((a.get m).get (j m)) x := by
  simp only [weightedT, mulT, featureT_val]

omit [DecidableEq V] in
theorem weightedT_ops (φ : (V → K) × (V → K) → V → K) (a : Rect V K) (z : V → K) (x : V)
    (j : Index a) (ha : 1 ≤ a.length) : (weightedT φ a z x j).ops = a.length := by
  simp only [weightedT, mulT_ops, featureT_ops]
  omega

/-- One moment table of the large cross block, read from the formed features
as stored values. -/
def momentT (a b : Rect V K) (s : Finset V) (u : V → K) (i : Index a) (j : Index b) : Tallied K :=
  sumT s fun x =>
    mulT ⟨(weightedT Prod.fst a u x i).val, 0⟩ ⟨(featureT Prod.fst b x j).val, 0⟩

/-- The other moment table, on the other shore with the second components. -/
def momentT2 (a b : Rect V K) (t : Finset V) (v : V → K) (i : Index a) (j : Index b) : Tallied K :=
  sumT t fun y =>
    mulT ⟨(weightedT Prod.snd a v y i).val, 0⟩ ⟨(featureT Prod.snd b y j).val, 0⟩

/-- The pairing of two tables of equal shape. -/
def pairingT {ι κ : Type} [Fintype ι] [Fintype κ] (M N : ι → κ → Tallied K) : Tallied K :=
  sumT univ fun i => sumT univ fun j => mulT ⟨(M i j).val, 0⟩ ⟨(N i j).val, 0⟩

/-- The large cross block in three stages: the weighted features of both groups
are formed once on each shore, the two moment tables are formed from them, and
the tables are paired. Each stage reads the results of the earlier stages as
stored values. -/
def pairT (a b : Rect V K) (s t : Finset V) (u v : V → K) : Tallied K :=
  ⟨(pairingT (momentT a b s u) (momentT2 a b t v)).val,
    (∑ x ∈ s, ∑ i, (weightedT Prod.fst a u x i).ops) +
      (∑ x ∈ s, ∑ j, (featureT Prod.fst b x j).ops) +
      (∑ y ∈ t, ∑ i, (weightedT Prod.snd a v y i).ops) +
      (∑ y ∈ t, ∑ j, (featureT Prod.snd b y j).ops) +
      (∑ i, ∑ j, (momentT a b s u i j).ops) + (∑ i, ∑ j, (momentT2 a b t v i j).ops) +
      (pairingT (momentT a b s u) (momentT2 a b t v)).ops⟩

omit [DecidableEq V] in
theorem momentT_val (a b : Rect V K) (s : Finset V) (u : V → K) (i : Index a) (j : Index b) :
    (momentT a b s u i j).val = moment s u (first a) (first b) i j := by
  simp only [momentT, sumT_val, mulT, weightedT_val, featureT_val, moment, first]

omit [DecidableEq V] in
theorem momentT2_val (a b : Rect V K) (t : Finset V) (v : V → K) (i : Index a) (j : Index b) :
    (momentT2 a b t v i j).val = moment t v (second a) (second b) i j := by
  simp only [momentT2, sumT_val, mulT, weightedT_val, featureT_val, moment, second]

omit [DecidableEq V] in
theorem pairingT_val {ι κ : Type} [Fintype ι] [Fintype κ] (M N : ι → κ → Tallied K) :
    (pairingT M N).val = ∑ i, ∑ j, (M i j).val * (N i j).val := by
  simp only [pairingT, sumT_val, mulT]

omit [DecidableEq V] in
theorem pairT_val (a b : Rect V K) (s t : Finset V) (u v : V → K) :
    (pairT a b s t u v).val = pair a b s t u v := by
  simp only [pairT, pairingT_val, momentT_val, momentT2_val, pair]

omit [DecidableEq V] in
/-- The operations of the large cross block: the features, at most
`(a.length + b.length)` per vertex and index, the two tables, at most two per
index pair and vertex, and the pairing, at most two per index pair plus one per
index. The extra per-index term covers the outer accumulation when the second
index set is empty. -/
theorem pairT_ops_le (a b : Rect V K) (s t : Finset V) (u v : V → K) (ha : 1 ≤ a.length)
    (_hb : 1 ≤ b.length) (hS : 1 ≤ s.card + t.card) :
    (pairT a b s t u v).ops ≤
      (a.length + b.length) * (s.card + t.card) *
          (Fintype.card (Index a) + Fintype.card (Index b)) +
        4 * (Fintype.card (Index a) * Fintype.card (Index b)) * (s.card + t.card) +
        (Fintype.card (Index a) + Fintype.card (Index b)) := by
  have e1 : (∑ x ∈ s, ∑ i, (weightedT Prod.fst a u x i).ops) =
      s.card * (Fintype.card (Index a) * a.length) := by
    simp only [weightedT_ops _ _ _ _ _ ha, Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ]
  have e2 : (∑ x ∈ s, ∑ j, (featureT Prod.fst b x j).ops) =
      s.card * (Fintype.card (Index b) * (b.length - 1)) := by
    simp only [featureT_ops, Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ]
  have e3 : (∑ y ∈ t, ∑ i, (weightedT Prod.snd a v y i).ops) =
      t.card * (Fintype.card (Index a) * a.length) := by
    simp only [weightedT_ops _ _ _ _ _ ha, Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ]
  have e4 : (∑ y ∈ t, ∑ j, (featureT Prod.snd b y j).ops) =
      t.card * (Fintype.card (Index b) * (b.length - 1)) := by
    simp only [featureT_ops, Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ]
  have m1 (i : Index a) (j : Index b) : (momentT a b s u i j).ops ≤ 2 * s.card := by
    rw [momentT, sumT_mul_pure_ops]
    omega
  have m2 (i : Index a) (j : Index b) : (momentT2 a b t v i j).ops ≤ 2 * t.card := by
    rw [momentT2, sumT_mul_pure_ops]
    omega
  have e5 : (∑ i, ∑ j, (momentT a b s u i j).ops) ≤
      Fintype.card (Index a) * (Fintype.card (Index b) * (2 * s.card)) := by
    calc _ ≤ ∑ i, ∑ j, 2 * s.card := sum_le_sum fun i _ => sum_le_sum fun j _ => m1 i j
      _ = Fintype.card (Index a) * (Fintype.card (Index b) * (2 * s.card)) := by
        simp only [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ]
  have e6 : (∑ i, ∑ j, (momentT2 a b t v i j).ops) ≤
      Fintype.card (Index a) * (Fintype.card (Index b) * (2 * t.card)) := by
    calc _ ≤ ∑ i, ∑ j, 2 * t.card := sum_le_sum fun i _ => sum_le_sum fun j _ => m2 i j
      _ = Fintype.card (Index a) * (Fintype.card (Index b) * (2 * t.card)) := by
        simp only [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ]
  have e7 : (pairingT (momentT a b s u) (momentT2 a b t v)).ops ≤
      2 * (Fintype.card (Index a) * Fintype.card (Index b)) +
        (Fintype.card (Index a) + Fintype.card (Index b)) := by
    rw [pairingT, sumT_sumT_ops]
    simp only [Finset.card_univ]
    have term (i : Index a) (j : Index b) :
        ((mulT ⟨(momentT a b s u i j).val, 0⟩ ⟨(momentT2 a b t v i j).val, 0⟩ : Tallied K).ops) ≤ 1 := by
      simp [mulT]
    have hd : (∑ i : Index a, ∑ j : Index b,
        ((mulT ⟨(momentT a b s u i j).val, 0⟩ ⟨(momentT2 a b t v i j).val, 0⟩ : Tallied K).ops)) ≤
        Fintype.card (Index a) * Fintype.card (Index b) := by
      calc _ ≤ ∑ i : Index a, ∑ j : Index b, 1 :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => term i j
        _ = Fintype.card (Index a) * Fintype.card (Index b) := by
          simp only [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, mul_one]
    have h₁ : Fintype.card (Index a) * (Fintype.card (Index b) - 1) ≤
        Fintype.card (Index a) * Fintype.card (Index b) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h₂ : Fintype.card (Index a) - 1 ≤ Fintype.card (Index a) := Nat.sub_le _ _
    nlinarith
  rw [pairT, e1, e2, e3, e4]
  have hf : s.card * (Fintype.card (Index a) * a.length) +
      s.card * (Fintype.card (Index b) * (b.length - 1)) +
      t.card * (Fintype.card (Index a) * a.length) +
      t.card * (Fintype.card (Index b) * (b.length - 1)) ≤
      (a.length + b.length) * (s.card + t.card) *
        (Fintype.card (Index a) + Fintype.card (Index b)) := by
    have hX : Fintype.card (Index a) * a.length +
        Fintype.card (Index b) * (b.length - 1) ≤
        (Fintype.card (Index a) + Fintype.card (Index b)) * (a.length + b.length) := by
      have h₁ : Fintype.card (Index b) * (b.length - 1) ≤ Fintype.card (Index b) * b.length :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h₂ : 0 ≤ Fintype.card (Index b) * a.length := Nat.zero_le _
      have h₃ : 0 ≤ Fintype.card (Index a) * b.length := Nat.zero_le _
      nlinarith
    have hsum : s.card * (Fintype.card (Index a) * a.length) +
        s.card * (Fintype.card (Index b) * (b.length - 1)) +
        t.card * (Fintype.card (Index a) * a.length) +
        t.card * (Fintype.card (Index b) * (b.length - 1)) =
        (s.card + t.card) * (Fintype.card (Index a) * a.length +
          Fintype.card (Index b) * (b.length - 1)) := by ring
    rw [hsum]
    calc (s.card + t.card) * (Fintype.card (Index a) * a.length +
          Fintype.card (Index b) * (b.length - 1)) ≤
          (s.card + t.card) *
          ((Fintype.card (Index a) + Fintype.card (Index b)) * (a.length + b.length)) :=
        Nat.mul_le_mul_left _ hX
      _ = (a.length + b.length) * (s.card + t.card) *
          (Fintype.card (Index a) + Fintype.card (Index b)) := by ring
  have ht : Fintype.card (Index a) * (Fintype.card (Index b) * (2 * s.card)) +
      Fintype.card (Index a) * (Fintype.card (Index b) * (2 * t.card)) +
      (2 * (Fintype.card (Index a) * Fintype.card (Index b)) +
        (Fintype.card (Index a) + Fintype.card (Index b))) ≤
      4 * (Fintype.card (Index a) * Fintype.card (Index b)) * (s.card + t.card) +
        (Fintype.card (Index a) + Fintype.card (Index b)) := by
    have h₁ : Fintype.card (Index a) * (Fintype.card (Index b) * (2 * s.card)) +
        Fintype.card (Index a) * (Fintype.card (Index b) * (2 * t.card)) =
        2 * (Fintype.card (Index a) * Fintype.card (Index b)) * (s.card + t.card) := by ring
    rw [h₁]
    have h₂ : 2 * (Fintype.card (Index a) * Fintype.card (Index b)) ≤
        2 * (Fintype.card (Index a) * Fintype.card (Index b)) * (s.card + t.card) :=
      Nat.le_mul_of_pos_right _ hS
    calc 2 * (Fintype.card (Index a) * Fintype.card (Index b)) * (s.card + t.card) +
          (2 * (Fintype.card (Index a) * Fintype.card (Index b)) +
            (Fintype.card (Index a) + Fintype.card (Index b))) ≤
        2 * (Fintype.card (Index a) * Fintype.card (Index b)) * (s.card + t.card) +
          (2 * (Fintype.card (Index a) * Fintype.card (Index b)) * (s.card + t.card) +
            (Fintype.card (Index a) + Fintype.card (Index b))) :=
          Nat.add_le_add_left (Nat.add_le_add_right h₂ _) _
      _ = 4 * (Fintype.card (Index a) * Fintype.card (Index b)) * (s.card + t.card) +
          (Fintype.card (Index a) + Fintype.card (Index b)) := by ring
  linarith

/-- The cross block of a group of strips between two shores. -/
def blockT : (R : ℕ) → (u v : V → K) → Rect V K → Finset V → Finset V → Tallied K
  | _, u, v, [], s, t => if s.card + t.card ≤ 1 then ⟨0, 0⟩
    else mulT (sumT s fun x => ⟨u x, 0⟩) (sumT t fun y => ⟨v y, 0⟩)
  | _, u, v, [w], s, t => if s.card + t.card ≤ 1 then ⟨0, 0⟩ else factorT u v w s t
  | R, u, v, w :: z :: c, s, t => if s.card + t.card ≤ 1 then ⟨0, 0⟩
    else if s.card + t.card < R ^ ((w :: z :: c).length / 2) then directT u v (w :: z :: c) s t
    else pairT ((w :: z :: c).take ((w :: z :: c).length / 2))
      ((w :: z :: c).drop ((w :: z :: c).length / 2)) s t u v

omit [DecidableEq V] in
theorem blockT_val (R : ℕ) (u v : V → K) : ∀ (a : Rect V K) (s t : Finset V),
    (blockT R u v a s t).val = ∑ x ∈ s, ∑ y ∈ t, u x * v y * point a x y
  | [], s, t => by
    rw [blockT]
    split
    · next h =>
      have he : s = ∅ ∨ t = ∅ := by
        have h' : s.card = 0 ∨ t.card = 0 := by omega
        rcases h' with h' | h'
        · exact Or.inl (Finset.card_eq_zero.mp h')
        · exact Or.inr (Finset.card_eq_zero.mp h')
      rcases he with he | he <;> subst he <;> simp
    · simp only [sumT_val, mulT]
      rw [Finset.sum_mul_sum]
      simp [point]
  | [w], s, t => by
    rw [blockT]
    split
    · next h =>
      have he : s = ∅ ∨ t = ∅ := by
        have h' : s.card = 0 ∨ t.card = 0 := by omega
        rcases h' with h' | h'
        · exact Or.inl (Finset.card_eq_zero.mp h')
        · exact Or.inr (Finset.card_eq_zero.mp h')
      rcases he with he | he <;> subst he <;> simp
    · rw [factorT_val]
      simp [point]
  | w :: z :: c, s, t => by
    rw [blockT]
    split
    · next h =>
      have he : s = ∅ ∨ t = ∅ := by
        have h' : s.card = 0 ∨ t.card = 0 := by omega
        rcases h' with h' | h'
        · exact Or.inl (Finset.card_eq_zero.mp h')
        · exact Or.inr (Finset.card_eq_zero.mp h')
      rcases he with he | he <;> subst he <;> simp
    · split
      · rw [directT_val]
      · rw [pairT_val, pair_eq, List.take_append_drop]

omit [DecidableEq V] in
/-- The small cross block at the schoolbook exponent: every reconstructed
entry costs at most `2R` per strip, and the small regime `S < R^(p/2)` turns
the pair sum into one factor of `R^p`. -/
private theorem direct_bound (R : ℕ) (u v : V → K) (a : Rect V K) (s t : Finset V)
    (hR : 1 ≤ R) (hp : 2 ≤ a.length) (ha : ∀ w ∈ a, w.length ≤ R)
    (hlt : s.card + t.card < R ^ (a.length / 2)) :
    (directT u v a s t).ops ≤ (10 * a.length + 20) * (s.card + t.card) * R ^ a.length := by
  have hk : a.length / 2 ≤ a.length := Nat.div_le_self _ _
  have hpk : 1 ≤ a.length - a.length / 2 := by omega
  have hsum : (a.map fun w => 2 * w.length - 1).sum ≤ a.length * (2 * R) := by
    have : (a.map fun w => 2 * w.length - 1).sum ≤ (a.map fun _ => 2 * R).sum :=
      List.sum_le_sum fun w hw => by have := ha w hw; omega
    rwa [List.map_const', List.sum_replicate, Nat.nsmul_eq_mul] at this
  have hd := directT_ops_le u v a s t
  have hC : (a.map fun w => 2 * w.length - 1).sum + a.length + 2 ≤
      a.length * (2 * R) + a.length + 2 := by omega
  have hst : s.card * t.card ≤ (s.card + t.card) * (s.card + t.card) :=
    Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hS : s.card + t.card ≤ R ^ (a.length / 2) := Nat.le_of_lt hlt
  have h₁ : s.card * t.card * ((a.map fun w => 2 * w.length - 1).sum + a.length + 2) ≤
      (s.card + t.card) * R ^ (a.length / 2) * (a.length * (2 * R) + a.length + 2) := by
    calc _ ≤ (s.card + t.card) * (s.card + t.card) *
        (a.length * (2 * R) + a.length + 2) := Nat.mul_le_mul hst hC
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS)
  have h₂ : s.card * (t.card - 1) + s.card ≤ (s.card + t.card) * R ^ (a.length / 2) := by
    have hk1 : 1 ≤ R ^ (a.length / 2) := Nat.one_le_pow _ _ hR
    rcases Nat.eq_zero_or_pos t.card with h0 | h0
    · rw [h0, Nat.zero_sub, mul_zero, zero_add]
      exact Nat.le_mul_of_pos_right _ hk1
    · have h₅ : s.card ≤ s.card * t.card := by
        simpa using Nat.mul_le_mul_left s.card h0
      have h₆ : s.card * (t.card - 1) + s.card = s.card * t.card := by
        rw [Nat.mul_sub, mul_one]
        omega
      have h₇ : s.card * t.card ≤ (s.card + t.card) * R ^ (a.length / 2) :=
        Nat.mul_le_mul (Nat.le_add_right _ _) ((Nat.le_add_left _ _).trans hS)
      rw [h₆]
      exact h₇
  have h₃ : (directT u v a s t).ops ≤
      (s.card + t.card) * R ^ (a.length / 2) * (a.length * (2 * R) + a.length + 3) := by
    have e : (s.card + t.card) * R ^ (a.length / 2) * (a.length * (2 * R) + a.length + 2) +
        (s.card + t.card) * R ^ (a.length / 2) =
        (s.card + t.card) * R ^ (a.length / 2) * (a.length * (2 * R) + a.length + 3) := by ring
    rw [← e]
    have hs : s.card ≤ s.card * t.card + s.card := Nat.le_add_left _ _
    omega
  have h₄ : a.length * (2 * R) + a.length + 3 ≤ (10 * a.length + 20) * R := by
    have hpR : a.length ≤ a.length * R := by simpa using Nat.mul_le_mul_left a.length hR
    have h3R : 3 ≤ 3 * R := by simpa using Nat.mul_le_mul_left 3 hR
    calc a.length * (2 * R) + a.length + 3 = 2 * (a.length * R) + a.length + 3 := by ring
      _ ≤ 2 * (a.length * R) + a.length * R + 3 * R :=
          Nat.add_le_add (Nat.add_le_add le_rfl hpR) h3R
      _ = 3 * (a.length * R) + 3 * R := by ring
      _ ≤ 10 * (a.length * R) + 20 * R :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
      _ = (10 * a.length + 20) * R := by ring
  have h₅ : R ^ (a.length / 2) * ((10 * a.length + 20) * R) ≤
      (10 * a.length + 20) * R ^ a.length := by
    have hRpk : R ≤ R ^ (a.length - a.length / 2) := by
      simpa using Nat.pow_le_pow_right hR hpk
    calc R ^ (a.length / 2) * ((10 * a.length + 20) * R)
        = (10 * a.length + 20) * (R ^ (a.length / 2) * R) := by ring
      _ ≤ (10 * a.length + 20) * (R ^ (a.length / 2) * R ^ (a.length - a.length / 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hRpk)
      _ = (10 * a.length + 20) * R ^ a.length := by
          rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  calc (directT u v a s t).ops
      ≤ (s.card + t.card) * R ^ (a.length / 2) * (a.length * (2 * R) + a.length + 3) := h₃
    _ = (s.card + t.card) * (R ^ (a.length / 2) * (a.length * (2 * R) + a.length + 3)) := by ring
    _ ≤ (s.card + t.card) * (R ^ (a.length / 2) * ((10 * a.length + 20) * R)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₄)
    _ ≤ (s.card + t.card) * ((10 * a.length + 20) * R ^ a.length) :=
        Nat.mul_le_mul_left _ h₅
    _ = (10 * a.length + 20) * (s.card + t.card) * R ^ a.length := by ring

omit [DecidableEq V] in
/-- The large cross block at the schoolbook exponent: the two index sets have
at most `R^p` pairs in total, and the features cost at most `p` per vertex and
index. -/
private theorem pair_bound (R : ℕ) (u v : V → K) (a : Rect V K) (s t : Finset V)
    (hR : 1 ≤ R) (hp : 2 ≤ a.length) (ha : ∀ w ∈ a, w.length ≤ R)
    (hS : 1 ≤ s.card + t.card) :
    (pairT (a.take (a.length / 2)) (a.drop (a.length / 2)) s t u v).ops ≤
      (10 * a.length + 20) * (s.card + t.card) * R ^ a.length := by
  have hk : a.length / 2 ≤ a.length := Nat.div_le_self _ _
  have hk1 : 1 ≤ a.length / 2 := by omega
  have ha1 : 1 ≤ (a.take (a.length / 2)).length := by
    rw [List.length_take_of_le hk]; exact hk1
  have hb1 : 1 ≤ (a.drop (a.length / 2)).length := by rw [List.length_drop]; omega
  have hAB : (a.take (a.length / 2)).length + (a.drop (a.length / 2)).length = a.length := by
    rw [List.length_take_of_le hk, List.length_drop, Nat.add_sub_of_le hk]
  obtain ⟨hX, hY⟩ := dimensions R a ha (a.length / 2) hk
  have hXp : Fintype.card (Index (a.take (a.length / 2))) ≤ R ^ a.length :=
    hX.trans (Nat.pow_le_pow_right hR (by omega))
  have hYp : Fintype.card (Index (a.drop (a.length / 2))) ≤ R ^ a.length :=
    hY.trans (Nat.pow_le_pow_right hR (by omega))
  have hXY : Fintype.card (Index (a.take (a.length / 2))) *
      Fintype.card (Index (a.drop (a.length / 2))) ≤ R ^ a.length :=
    calc _ ≤ R ^ (a.length / 2) * R ^ (a.length - a.length / 2) := Nat.mul_le_mul hX hY
      _ = R ^ a.length := by rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  have hsum : Fintype.card (Index (a.take (a.length / 2))) +
      Fintype.card (Index (a.drop (a.length / 2))) ≤ 2 * R ^ a.length :=
    calc _ ≤ R ^ a.length + R ^ a.length := Nat.add_le_add hXp hYp
      _ = 2 * R ^ a.length := by ring
  have hpo := pairT_ops_le (a.take (a.length / 2)) (a.drop (a.length / 2)) s t u v ha1 hb1 hS
  have h₁ : ((a.take (a.length / 2)).length + (a.drop (a.length / 2)).length) *
      (s.card + t.card) *
      (Fintype.card (Index (a.take (a.length / 2))) +
        Fintype.card (Index (a.drop (a.length / 2)))) ≤
      a.length * (s.card + t.card) * (2 * R ^ a.length) := by
    rw [hAB]
    exact Nat.mul_le_mul_left _ hsum
  have h₂ : 4 * (Fintype.card (Index (a.take (a.length / 2))) *
      Fintype.card (Index (a.drop (a.length / 2)))) * (s.card + t.card) ≤
      4 * R ^ a.length * (s.card + t.card) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hXY)
  calc (pairT (a.take (a.length / 2)) (a.drop (a.length / 2)) s t u v).ops
      ≤ _ := hpo
    _ ≤ a.length * (s.card + t.card) * (2 * R ^ a.length) +
        4 * R ^ a.length * (s.card + t.card) + 2 * R ^ a.length :=
        Nat.add_le_add (Nat.add_le_add h₁ h₂) hsum
    _ = (2 * a.length + 4) * ((s.card + t.card) * R ^ a.length) + 2 * R ^ a.length := by ring
    _ ≤ (2 * a.length + 6) * ((s.card + t.card) * R ^ a.length) := by
        have hextra : 2 * R ^ a.length ≤ 2 * ((s.card + t.card) * R ^ a.length) :=
          Nat.mul_le_mul_left _ (by
            simpa [Nat.mul_comm] using Nat.le_mul_of_pos_right (R ^ a.length) hS)
        nlinarith
    _ ≤ (10 * a.length + 20) * ((s.card + t.card) * R ^ a.length) :=
        Nat.mul_le_mul_right _ (by omega)
    _ = (10 * a.length + 20) * (s.card + t.card) * R ^ a.length := by ring

omit [DecidableEq V] in
theorem blockT_ops_at (R T : ℕ) (hT : T ≤ R) (u v : V → K) (hR : 1 ≤ R) :
    ∀ (a : Rect V K) (s t : Finset V), (∀ w ∈ a, w.length ≤ R) →
      (blockT T u v a s t).ops ≤ (10 * a.length + 20) * (s.card + t.card) * R ^ a.length
  | [], s, t, _ => by
    rw [blockT]
    split
    · simp
    · simp only [mulT_ops, sumT_pure_ops, List.length_nil, pow_zero, mul_one]
      omega
  | [w], s, t, hw => by
    rw [blockT]
    split
    · simp
    · next h =>
      have hS : 2 ≤ s.card + t.card := by omega
      have hw' : w.length ≤ R := hw w (by simp)
      have hf := factorT_ops_le u v w s t
      have h₁ : 2 * w.length * (s.card + t.card) ≤ 2 * R * (s.card + t.card) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw')
      have h₂ : 2 * w.length ≤ R * (s.card + t.card) := by
        have : 2 * w.length ≤ 2 * R := Nat.mul_le_mul_left _ hw'
        have : 2 * R ≤ R * (s.card + t.card) := by
          have : R * 2 ≤ R * (s.card + t.card) := Nat.mul_le_mul_left _ hS
          omega
        omega
      simp only [List.length_cons, List.length_nil]
      have hgoal : (10 * (0 + 1) + 20) * (s.card + t.card) * R ^ (0 + 1) =
          30 * ((s.card + t.card) * R) := by ring
      rw [hgoal]
      calc (factorT u v w s t).ops
          ≤ 2 * w.length * (s.card + t.card) + 2 * w.length := hf
        _ ≤ 2 * R * (s.card + t.card) + R * (s.card + t.card) := Nat.add_le_add h₁ h₂
        _ = 3 * ((s.card + t.card) * R) := by ring
        _ ≤ 30 * ((s.card + t.card) * R) := Nat.mul_le_mul_right _ (by omega)
  | w :: z :: c, s, t, hw => by
    rw [blockT]
    split
    · simp
    · next h =>
      have hS : 1 ≤ s.card + t.card := by omega
      have hp : 2 ≤ (w :: z :: c).length := by simp
      split
      · next hlt =>
          exact direct_bound R u v (w :: z :: c) s t hR hp hw
            (hlt.trans_le (Nat.pow_le_pow_left hT _))
      · next _ => exact pair_bound R u v (w :: z :: c) s t hR hp hw hS

omit [DecidableEq V] in
theorem blockT_ops_le (R : ℕ) (u v : V → K) (hR : 1 ≤ R) :
    ∀ (a : Rect V K) (s t : Finset V), (∀ w ∈ a, w.length ≤ R) →
      (blockT R u v a s t).ops ≤ (10 * a.length + 20) * (s.card + t.card) * R ^ a.length :=
  blockT_ops_at R R le_rfl u v hR

/-- The traversal of `count` on tallied values. An empty vertex list returns
the constant zero without charging the three additions of a split. -/
def countT (R : ℕ) (diag : Bool) (ks : List I) (u v : V → K) :
    (d : ℕ) → List V → (I → Store V K d) → Tallied K
  | 0, vs, a => leafT diag ks u v (fun i x y => a i x y) vs.toFinset
  | d+1, vs, a =>
    if vs.length = 0 then ⟨0, 0⟩ else
      addT (addT (addT
        (countT R diag ks u v d (left vs) (fun i => (a i).ll))
        (countT R diag ks u v d (right vs) (fun i => (a i).rr)))
        (blockT R u v (ks.map fun i => (a i).lr) (left vs).toFinset (right vs).toFinset))
        (blockT R u v (ks.map fun i => (a i).rl) (right vs).toFinset (left vs).toFinset)

private theorem count_nil (R : ℕ) (diag : Bool) (ks : List I) (u v : V → K) :
    ∀ (d : ℕ) (a : I → Store V K d), count R diag ks u v d [] a = 0
  | 0, a => by simp [count, rect]
  | d+1, a => by simp [count, count_nil, rectangle_eq, left, right]

theorem countT_val (R : ℕ) (diag : Bool) (ks : List I) (u v : V → K)
    (d : ℕ) (vs : List V) (a : I → Store V K d) :
    (countT R diag ks u v d vs a).val = count R diag ks u v d vs a := by
  induction d generalizing vs with
  | zero => simp only [countT, count, leafT_val, rect]
  | succ d ih =>
    rw [countT, count]
    split
    · next h =>
      have hvs : vs = [] := List.length_eq_zero_iff.mp h
      subst hvs
      simp [count_nil, left, right, rectangle_eq]
    · simp only [addT, ih, blockT_val, rectangle_eq]

/-- The width used in the estimate need not be known at run time.
Any smaller cutoff base is valid, including one for unconditional pairing. -/
theorem countT_ops_at (R T : ℕ) (hT : T ≤ R) (diag : Bool) (ks : List I) (u v : V → K) (hR : 1 ≤ R) :
    ∀ (d : ℕ) (vs : List V) (a : I → Store V K d), vs.length ≤ 2 ^ d →
      (∀ i ∈ ks, Fits R d (a i)) →
      (countT T diag ks u v d vs a).ops ≤
        vs.length * (ks.length + 3 + d * (2 * (10 * ks.length + 20) * R ^ ks.length + 3)) := by
  intro d
  induction d with
  | zero =>
    intro vs a hd _
    have h1 : vs.length ≤ 1 := by simpa using hd
    have hc : vs.toFinset.card ≤ 1 := (List.toFinset_card_le _).trans h1
    have hl := leafT_ops_le diag ks u v (fun i x y => a i x y) vs.toFinset
    have hsq : vs.toFinset.card * vs.toFinset.card ≤ vs.toFinset.card := by
      have : vs.toFinset.card ≤ 1 := hc
      nlinarith
    have h₁ : vs.toFinset.card * vs.toFinset.card * (ks.length + 3) ≤
        vs.length * (ks.length + 3) :=
      (Nat.mul_le_mul_right _ hsq).trans (Nat.mul_le_mul_right _ (List.toFinset_card_le _))
    simp only [countT] at hl ⊢
    have h₂ : vs.toFinset.card * vs.toFinset.card * (ks.length + 3) ≤
        vs.length * (ks.length + 3 + 0 * (2 * (10 * ks.length + 20) * R ^ ks.length + 3)) := by
      simpa using h₁
    omega
  | succ d ih =>
    intro vs a hd hf
    rw [countT]
    split
    · simp
    · next hne =>
      have hS : 1 ≤ vs.length := Nat.pos_of_ne_zero hne
      have hlen : (left vs).length + (right vs).length = vs.length := by
        rw [← List.length_append, join]
      have hl := ih (left vs) (fun i => (a i).ll)
        (by rw [left, List.length_take]; have := Nat.div_le_self vs.length 2; omega)
        (fun i hi => (hf i hi).2.2.1)
      have hr := ih (right vs) (fun i => (a i).rr)
        (by rw [right, List.length_drop]; omega)
        (fun i hi => (hf i hi).2.2.2)
      have hlr := blockT_ops_at R T hT u v hR (ks.map fun i => (a i).lr)
        (left vs).toFinset (right vs).toFinset
        (fun w hw => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw; exact (hf i hi).1)
      have hrl := blockT_ops_at R T hT u v hR (ks.map fun i => (a i).rl)
        (right vs).toFinset (left vs).toFinset
        (fun w hw => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw; exact (hf i hi).2.1)
      simp only [List.length_map] at hlr hrl
      have hLT : (left vs).toFinset.card + (right vs).toFinset.card ≤ vs.length := by
        have := List.toFinset_card_le (left vs)
        have := List.toFinset_card_le (right vs)
        omega
      have hcross : (10 * ks.length + 20) * ((left vs).toFinset.card + (right vs).toFinset.card) *
          R ^ ks.length ≤ (10 * ks.length + 20) * vs.length * R ^ ks.length :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hLT)
      have hZ : (blockT T u v (ks.map fun i => (a i).lr)
          (left vs).toFinset (right vs).toFinset).ops ≤
          (10 * ks.length + 20) * vs.length * R ^ ks.length := hlr.trans hcross
      have hW : (blockT T u v (ks.map fun i => (a i).rl)
          (right vs).toFinset (left vs).toFinset).ops ≤
          (10 * ks.length + 20) * vs.length * R ^ ks.length := by
        have e : (right vs).toFinset.card + (left vs).toFinset.card =
            (left vs).toFinset.card + (right vs).toFinset.card := Nat.add_comm _ _
        rw [e] at hrl
        exact hrl.trans hcross
      have h3 : 3 ≤ 3 * vs.length := by simpa using Nat.mul_le_mul_left 3 hS
      have hsum : (left vs).length *
          (ks.length + 3 + d * (2 * (10 * ks.length + 20) * R ^ ks.length + 3)) +
          (right vs).length *
          (ks.length + 3 + d * (2 * (10 * ks.length + 20) * R ^ ks.length + 3)) =
          vs.length * (ks.length + 3 + d * (2 * (10 * ks.length + 20) * R ^ ks.length + 3)) := by
        rw [← add_mul, hlen]
      have key : (countT T diag ks u v d (left vs) (fun i => (a i).ll)).ops +
          (countT T diag ks u v d (right vs) (fun i => (a i).rr)).ops +
          (blockT T u v (ks.map fun i => (a i).lr) (left vs).toFinset (right vs).toFinset).ops +
          (blockT T u v (ks.map fun i => (a i).rl) (right vs).toFinset (left vs).toFinset).ops + 3 ≤
          vs.length *
            (ks.length + 3 + (d + 1) * (2 * (10 * ks.length + 20) * R ^ ks.length + 3)) := by
        have hstep : (countT T diag ks u v d (left vs) (fun i => (a i).ll)).ops +
            (countT T diag ks u v d (right vs) (fun i => (a i).rr)).ops +
            (blockT T u v (ks.map fun i => (a i).lr) (left vs).toFinset (right vs).toFinset).ops +
            (blockT T u v (ks.map fun i => (a i).rl) (right vs).toFinset (left vs).toFinset).ops + 3 ≤
            (left vs).length *
              (ks.length + 3 + d * (2 * (10 * ks.length + 20) * R ^ ks.length + 3)) +
              (right vs).length *
              (ks.length + 3 + d * (2 * (10 * ks.length + 20) * R ^ ks.length + 3)) +
              ((10 * ks.length + 20) * vs.length * R ^ ks.length) +
              ((10 * ks.length + 20) * vs.length * R ^ ks.length) + 3 * vs.length := by
          gcongr
        calc _ ≤ _ := hstep
          _ = vs.length * (ks.length + 3 + d * (2 * (10 * ks.length + 20) * R ^ ks.length + 3)) +
              2 * ((10 * ks.length + 20) * vs.length * R ^ ks.length) + 3 * vs.length := by
              rw [hsum]; ring
          _ = vs.length *
              (ks.length + 3 + (d + 1) * (2 * (10 * ks.length + 20) * R ^ ks.length + 3)) := by
              ring
      simp only [addT]
      omega

/-- The operations of the tallied traversal: the natural-number form of
`traversalRate` at the schoolbook exponent, under the stored width bound. -/
theorem countT_ops_le (R : ℕ) (diag : Bool) (ks : List I) (u v : V → K) (hR : 1 ≤ R) :
    ∀ (d : ℕ) (vs : List V) (a : I → Store V K d), vs.length ≤ 2 ^ d →
      (∀ i ∈ ks, Fits R d (a i)) →
      (countT R diag ks u v d vs a).ops ≤
        vs.length * (ks.length + 3 + d * (2 * (10 * ks.length + 20) * R ^ ks.length + 3)) :=
  countT_ops_at R R le_rfl diag ks u v hR

/-- The tallied traversal bound is the natural-number cast of the abstract
`traversalRate` at the schoolbook exponent three. -/
theorem countT_rate (d p R S : ℕ) :
    (S * (p + 3 + d * (2 * (10 * p + 20) * R ^ p + 3)) : ℝ) =
      S * traversalRate d p R 3 := by
  simp only [traversalRate, overhead, exponent]
  norm_num

/-- The ring operations of the tallied traversal stay within the abstract
traversal rate at the schoolbook exponent. -/
theorem countT_ops_rate (R : ℕ) (diag : Bool) (ks : List I) (u v : V → K) (hR : 1 ≤ R)
    (d : ℕ) (vs : List V) (a : I → Store V K d) (hd : vs.length ≤ 2 ^ d)
    (hf : ∀ i ∈ ks, Fits R d (a i)) :
    ((countT R diag ks u v d vs a).ops : ℝ) ≤ vs.length * traversalRate d ks.length R 3 := by
  have h := countT_ops_le R diag ks u v hR d vs a hd hf
  have e := countT_rate d ks.length R vs.length
  rw [← e]
  exact_mod_cast h

/-- The column price of one ring operation on residues modulo `p ≤ 2^b`: a
sum by `Bits.plus` takes `2(b+1)` columns and a product by `Bits.times` takes
`4b(b+1)`. Their common bound is `2(b+1)(2b+1)`. -/
def opColumns (b : ℕ) : ℕ := 2 * (b + 1) * (2 * b + 1)

theorem plus_le_columns {p : ℕ} [NeZero p] (b : ℕ) (hp : p ≤ 2^b) (x y : ZMod p) :
    (Bits.plus b p x.val y.val).2 ≤ opColumns b := by
  rw [Bits.plus_spec b hp x y]
  unfold opColumns
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem times_le_columns {p : ℕ} [NeZero p] (b : ℕ) (hp : p ≤ 2^b) (x y : ZMod p) :
    (Bits.times b p x.val b y.val).2 ≤ opColumns b := by
  rw [Bits.times_spec b hp x y]
  unfold opColumns
  calc 4 * (b + 1) * b = 2 * (b + 1) * (2 * b) := by ring
    _ ≤ 2 * (b + 1) * (2 * b + 1) := Nat.mul_le_mul_left _ (by omega)

/-- The tallied traversal with every ring operation at the column price of a
product modulo `p ≤ 2^b`. -/
theorem countT_columns_le (R : ℕ) (diag : Bool) (ks : List I) (u v : V → K) (hR : 1 ≤ R)
    (b : ℕ) (d : ℕ) (vs : List V) (a : I → Store V K d) (hd : vs.length ≤ 2 ^ d)
    (hf : ∀ i ∈ ks, Fits R d (a i)) :
    (countT R diag ks u v d vs a).ops * opColumns b ≤
      vs.length * (ks.length + 3 + d * (2 * (10 * ks.length + 20) * R ^ ks.length + 3)) *
        opColumns b :=
  Nat.mul_le_mul_right _ (countT_ops_le R diag ks u v hR d vs a hd hf)

end ring

section stored
variable [Fintype V] [DecidableEq V] [Field K]
open Sparse

/-- The traversal of the kernels stored over `K` from the host, on tallied
values. -/
def storedT (o : Order V) (N : V → List V) (R : ℕ) (diag : Bool) (ks : List (List (V → K)))
    (u v : V → K) : Tallied K :=
  countT R diag ks u v (depth o) o.vertices (stored o (buildOver K N (depth o) o.vertices))

theorem storedT_val (o : Order V) (N : V → List V) (R : ℕ) (diag : Bool) (ks : List (List (V → K)))
    (u v : V → K) :
    (storedT o N R diag ks u v).val =
      count R diag ks u v (depth o) o.vertices (stored o (buildOver K N (depth o) o.vertices)) :=
  countT_val R diag ks u v _ _ _

/-- The operations of the tallied traversal of the stored kernels, under the
width bound of the sparse plan. -/
theorem storedT_ops_le (o : Order V) (N : V → List V) (R r : ℕ) (diag : Bool)
    (ks : List (List (V → K))) (u v : V → K) (hR : 1 ≤ R)
    (h : bounded (host N) r (depth o) o.vertices)
    (hf : ∀ ws ∈ ks, width (depth o) r ws.length ≤ R) :
    (storedT o N R diag ks u v).ops ≤
      o.vertices.length * (ks.length + 3 + depth o * (2 * (10 * ks.length + 20) * R ^ ks.length + 3)) := by
  unfold storedT
  refine countT_ops_le R diag ks u v hR _ _ _ (Nat.le_pow_clog (by decide) _) ?_
  intro ws hm
  exact weaken (flip_fits (chain_fits o _ ws r (over_fits K _ _ _ _ h))) (hf ws hm)

/-- The traversal term of the budget at the schoolbook exponent is the count
of ring operations of the tallied traversal of the stored kernels. -/
theorem storedT_ops_rate (o : Order V) (N : V → List V) (R r : ℕ) (diag : Bool)
    (ks : List (List (V → K))) (u v : V → K) (hR : 1 ≤ R)
    (h : bounded (host N) r (depth o) o.vertices)
    (hf : ∀ ws ∈ ks, width (depth o) r ws.length ≤ R) :
    ((storedT o N R diag ks u v).ops : ℝ) ≤
      o.vertices.length * traversalRate (depth o) ks.length R 3 := by
  have hle := storedT_ops_le o N R r diag ks u v hR h hf
  have e := countT_rate (depth o) ks.length R o.vertices.length
  rw [← e]
  exact_mod_cast hle

end stored

end DyadicRank.Hier
