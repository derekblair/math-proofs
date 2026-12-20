import MathProofs.ATSPCore.TypedGates
import MathProofs.ATSPCore.TypedGuess
import MathProofs.ATSPCore.RecognizeBits
import MathProofs.ATSPCore.PolyArithmetic

/-! The consistency test of a guess, on bits. The guess enters the bank as one
wire per label for the anchor column and the second label, and one wire per
type and option for the pair of representatives. A word selected by such
wires is the price at the selected label, zero for an absent type. The
prototype of a type is a difference of two selected prices, its shift one
more, and the agreement of a row with a type is one equality of two words.
The test rebuilds on any extended bank and mask bank, so the oracle is the
generated program of the greedy deletion witness for consistency. -/
namespace ATSPCore.Circuit
open Finset Emit

variable {X : Type} {G : Bank X} {b : ℕ}

section Select
variable {α : Type} [Fintype α] [Enum α] {a b : X → ℤ} {k l n : ℕ}

/-- A word of a smaller cost is a word of a larger cost. -/
def WordBits.mono (h : WordBits G k n a) (e : k ≤ l) : WordBits G l n a :=
  fun i hi => (h i hi).mono e

/-- The word zero, one literal per bit. -/
def zeroWord (G : Bank X) (n : ℕ) : WordBits G 1 n (fun _ : X => (0:ℤ)) :=
  fun i _ => Has.lit G (digit 0 i)

/-- The gate budget of a word selected among `r` words of cost `k`. -/
def selCost (r k : ℕ) := r * (k + 2) + 1

/-- The word at index `q` of a family of words of one cost, selected by the
wires `q = t`: each bit is the disjunction of the selected bits. -/
def selWord (q : X → α) (h : ∀ t, G.At (fun z => q z = t)) (a : α → X → ℤ) (k : ℕ)
    (W : ∀ t, WordBits G k n (a t)) :
    WordBits G (Fintype.card α * (k+2) + 1) n (fun z => a (q z) z) :=
  fun j hj =>
    ((any _ fun t => (Has.input (h t)).bin (W t j hj) And).convert fun z => by
      constructor
      · rintro ⟨t, rfl, d⟩
        exact d
      · intro d
        exact ⟨q z, rfl, d⟩).mono (by simp only [Nat.zero_add]; exact le_rfl)

/-- The gate budget of the difference of two words. -/
def subCost (n k l : ℕ) := addCost n (addCost n k 1) (l+1)

/-- The difference of two words: one more than the first, then the complement
of the second. -/
def WordBits.sub (ha : WordBits G k n a) (hb : WordBits G l n b) :
    WordBits G (subCost n k l) n (fun x => a x - b x) :=
  (ha.addOne.add hb.inv).convert fun x => by ring

/-- The gate budget of a word chosen by one wire of cost `kc`. -/
def muxCost (kc kA kB : ℕ) := 2*kc + kA + kB + 4

/-- Two words of one width, chosen by one wire: the first where the wire holds
and the second where it does not. -/
def WordBits.mux {A B D : X → ℤ} {c : Wire X} {kc kA kB : ℕ} (hc : Has G kc c)
    (hA : WordBits G kA n A) (hB : WordBits G kB n B)
    (h₁ : ∀ z, c z → D z = A z) (h₀ : ∀ z, ¬ c z → D z = B z) :
    WordBits G (muxCost kc kA kB) n D :=
  fun j hj =>
    let both : Has G (kc + kA + 1 + (kc + 1 + kB + 1) + 1)
        (fun x => (c x → digit (A x) j) ∧ (¬ c x → digit (B x) j)) :=
      (hc.bin (hA j hj) (fun p q => p → q)).bin ((hc.neg).bin (hB j hj) (fun p q => p → q)) And
    (both.convert fun z => by
      constructor
      · rintro ⟨hA', hB'⟩
        by_cases h : c z
        · rw [h₁ z h]
          exact hA' h
        · rw [h₀ z h]
          exact hB' h
      · intro d
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [← h₁ z h]
          exact d
        · rw [← h₀ z h]
          exact d).mono (by unfold muxCost; omega)

end Select

variable {V : Type} {a : ℕ}

/-- The wires of a guess on a bank: the anchor column, the second label and the
pair of representatives of each type. -/
structure GuessBits (G : Bank X) (a : ℕ) (g : X → Typed.Guess V a) where
  anchor : ∀ u, G.At (fun z => (g z).1 = u)
  second : ∀ u, G.At (fun z => (g z).2.1 = u)
  reps : ∀ (i : Fin a) (t : Option (V × V)), G.At (fun z => (g z).2.2 i = t)

/-- The guess wires rebuild on any extension of the bank. -/
def GuessBits.weaken {D : Bank X} (gb : GuessBits G a g) (i : Into G D) : GuessBits D a g where
  anchor u := i (gb.anchor u)
  second u := i (gb.second u)
  reps k t := i (gb.reps k t)

/-- The price of the first representative of `t` to `v`, zero for an absent type. -/
def firstPrice (w : V → V → ℤ) : Option (V × V) → V → ℤ
  | none, _ => 0
  | some p, v => w p.1 v

/-- The price of the second representative of `t` to `v`. -/
def secondPrice (w : V → V → ℤ) : Option (V × V) → V → ℤ
  | none, _ => 0
  | some p, v => w p.2 v

variable [Fintype V] [Enum V] [DecidableEq V]

/-- The gate budget of the price of one representative to a column. -/
def repCost (n : ℕ) := selCost (n*n+1) 1

/-- The gate budget of the price of one representative to the anchor column. -/
def repAtCost (n : ℕ) := selCost n (repCost n)

/-- The gate budget of the prototype of one type at one column. -/
def protoCost (n b : ℕ) :=
  muxCost (n+1) (subCost (b+4) (repCost n) (repAtCost n)) (subCost (b+4) (repCost n) (repAtCost n))

/-- The gate budget of the prototype of one type at the second label. -/
def protoAtCost (n b : ℕ) := selCost n (protoCost n b)

/-- The gate budget of the shift of one row at one type. -/
def shiftCost (n b : ℕ) :=
  muxCost 0 (subCost (b+4) (selCost n 0) (protoAtCost n b)) (selCost n 0)

/-- The gate budget of the agreement of one row with one type at one column. -/
def agreeCost (n b : ℕ) := wordEqCost (b+3) 0 (addCost (b+4) (shiftCost n b) (protoCost n b))

/-- The gate budget of the consistency test for a guess with `a` types. -/
def guessCost (n a b : ℕ) := allCost n (a * (allCost n (agreeCost n b + 2) + 3) + 2)

section Spec
variable {V : Type} [DecidableEq V] {a : ℕ} {w : V → V → ℤ}

/-- The prototype of the pair `t` at column `v`, normalized at the anchor `c`:
the second representative's price difference at the first one's own column,
and the first one's elsewhere. -/
def protoAt (w : V → V → ℤ) (c : V) : Option (V × V) → V → ℤ
  | none, _ => 0
  | some p, v => if v = p.1 then w p.2 v - w p.2 c else w p.1 v - w p.1 c

/-- The shift of row `u` at type `i`. -/
def shiftAt (w : V → V → ℤ) (g : Typed.Guess V a) (u : V) (i : Fin a) : ℤ :=
  if u = g.1 then w u g.2.1 - protoAt w g.1 (g.2.2 i) g.2.1 else w u g.1

/-- Row `u` agrees with type `i` at column `v`. -/
def agreesAt (w : V → V → ℤ) (g : Typed.Guess V a) (u : V) (i : Fin a) (v : V) : Prop :=
  w u v = shiftAt w g u i + protoAt w g.1 (g.2.2 i) v

lemma protoAt_eq (c : V) (t : Option (V × V)) (v : V) :
    protoAt w c t v = Typed.protoOf w c t v := by
  cases t with
  | none => rfl
  | some p =>
    simp only [protoAt, Typed.protoOf]
    split
    all_goals rfl

lemma proto_eq (g : Typed.Guess V a) (i : Fin a) (v : V) :
    protoAt w g.1 (g.2.2 i) v = Typed.proto w g i v :=
  protoAt_eq g.1 (g.2.2 i) v

lemma shiftAt_eq (g : Typed.Guess V a) (u : V) (i : Fin a) :
    shiftAt w g u i = Typed.shift w g u i := by
  unfold shiftAt Typed.shift
  split
  · rw [proto_eq]
  · rfl

lemma agreesAt_iff (g : Typed.Guess V a) (u : V) (i : Fin a) (v : V) :
    agreesAt w g u i v ↔ Typed.Agrees w g u i v := by
  unfold agreesAt Typed.Agrees
  rw [shiftAt_eq, proto_eq]

end Spec

section Fits
variable {V : Type} [DecidableEq V] {a : ℕ} {w : V → V → ℤ}

lemma proto_fits {b : ℕ} (hw : ∀ u v, fits (w u v) b) (g : Typed.Guess V a) (i : Fin a) (v : V) :
    fits (protoAt w g.1 (g.2.2 i) v) (b+1) := by
  cases t : g.2.2 i with
  | none =>
    show fits 0 (b+1)
    exact ⟨by simp, by positivity⟩
  | some p =>
    simp only [protoAt]
    have h1 := hw p.2 v
    have h2 := hw p.2 g.1
    have h3 := hw p.1 v
    have h4 := hw p.1 g.1
    unfold fits at h1 h2 h3 h4 ⊢
    simp only [pow_succ] at *
    split <;> omega

lemma shift_fits {b : ℕ} (hw : ∀ u v, fits (w u v) b) (g : Typed.Guess V a) (u : V) (i : Fin a) :
    fits (shiftAt w g u i) (b+2) := by
  have hp := proto_fits hw g i g.2.1
  have h1 := hw u g.2.1
  have h2 := hw u g.1
  unfold shiftAt
  unfold fits at hp h1 h2 ⊢
  simp only [pow_succ] at *
  split <;> omega

lemma agree_fits {b : ℕ} (hw : ∀ u v, fits (w u v) b) (g : Typed.Guess V a) (u : V) (i : Fin a)
    (v : V) :
    fits (w u v - (shiftAt w g u i + protoAt w g.1 (g.2.2 i) v)) (b+3) ∧
      fits (w u v - (shiftAt w g u i + protoAt w g.1 (g.2.2 i) v) - 1) (b+3) := by
  have hp := proto_fits hw g i v
  have hs := shift_fits hw g u i
  have h := hw u v
  unfold fits at hp hs h ⊢
  simp only [pow_succ] at *
  constructor <;> omega

end Fits

omit [Fintype V] [Enum V] in
/-- The prototype at the column of the first representative: the second
representative's price difference. -/
lemma proto_first (w : X → V → V → ℤ) (i : Fin a) (v : V) (z : X) {g : X → Typed.Guess V a}
    (h : ((g z).2.2 i).map Prod.fst = some v) :
    protoAt (w z) (g z).1 ((g z).2.2 i) v =
      secondPrice (w z) ((g z).2.2 i) v - secondPrice (w z) ((g z).2.2 i) (g z).1 := by
  cases t : (g z).2.2 i with
  | none => rw [t] at h; simp at h
  | some p =>
    rw [t] at h
    simp only [Option.map_some, Option.some.injEq] at h
    simp only [protoAt]
    rw [ite_eq_left h.symm]
    rfl

omit [Fintype V] [Enum V] in
/-- The prototype at any other column: the first representative's price difference. -/
lemma proto_second (w : X → V → V → ℤ) (i : Fin a) (v : V) (z : X) {g : X → Typed.Guess V a}
    (h : ¬ ((g z).2.2 i).map Prod.fst = some v) :
    protoAt (w z) (g z).1 ((g z).2.2 i) v =
      firstPrice (w z) ((g z).2.2 i) v - firstPrice (w z) ((g z).2.2 i) (g z).1 := by
  cases t : (g z).2.2 i with
  | none => rfl
  | some p =>
    rw [t] at h
    simp only [Option.map_some, Option.some.injEq] at h
    simp only [protoAt]
    rw [ite_eq_right (Ne.symm h)]
    rfl

/-- Cleanness of the retained set for the guess `g`, on the price digits. -/
def guessClean {w : X → V → V → ℤ} {g : X → Typed.Guess V a} (gb : GuessBits G a g)
    (j : ∀ u v, TableBits G b (fun z => w z u v)) {M : V → Wire X} (h : Into (Bank.of M) G) :
    Has G (guessCost (Fintype.card V) a b)
      (fun z => ∀ u ∈ members M z, ∃ i, (g z).2.2 i ≠ none ∧
        ∀ v ∈ members M z, v ≠ u → agreesAt (w z) (g z) u i v) := by
  let n := Fintype.card V
  let B := b+4
  let price (u v : V) : WordBits G 0 B (fun z => w z u v) :=
    read_signed (n := B) (j u v).bound (j u v).read
  let price1 (u v : V) : WordBits G 1 B (fun z => w z u v) := (price u v).mono (Nat.le_succ 0)
  have card : Fintype.card (Option (V × V)) = n*n+1 := by simp [n]
  -- the price of a representative to a column, zero for an absent type
  let firstW (i : Fin a) (v : V) : WordBits G (repCost n) B
      (fun z => firstPrice (w z) ((g z).2.2 i) v) :=
    (selWord (fun z => (g z).2.2 i) (gb.reps i) (fun t z => firstPrice (w z) t v) 1
      (fun t => match t with | none => zeroWord G B | some p => price1 p.1 v)).mono (by
        rw [card]
        unfold repCost selCost
        omega)
  let secondW (i : Fin a) (v : V) : WordBits G (repCost n) B
      (fun z => secondPrice (w z) ((g z).2.2 i) v) :=
    (selWord (fun z => (g z).2.2 i) (gb.reps i) (fun t z => secondPrice (w z) t v) 1
      (fun t => match t with | none => zeroWord G B | some p => price1 p.2 v)).mono (by
        rw [card]
        unfold repCost selCost
        omega)
  -- the price of a representative to the anchor column
  let firstC (i : Fin a) : WordBits G (repAtCost n) B
      (fun z => firstPrice (w z) ((g z).2.2 i) (g z).1) :=
    selWord (fun z => (g z).1) gb.anchor (fun u z => firstPrice (w z) ((g z).2.2 i) u) (repCost n)
      (firstW i)
  let secondC (i : Fin a) : WordBits G (repAtCost n) B
      (fun z => secondPrice (w z) ((g z).2.2 i) (g z).1) :=
    selWord (fun z => (g z).1) gb.anchor (fun u z => secondPrice (w z) ((g z).2.2 i) u) (repCost n)
      (secondW i)
  -- the first representative of the type is `v`
  let isFirst (i : Fin a) (v : V) : Has G (n+1) (fun z => ((g z).2.2 i).map Prod.fst = some v) :=
    ((any _ fun u => Has.input (gb.reps i (some (v,u)))).convert fun z => by
      constructor
      · rintro ⟨u, e⟩
        rw [e]
        rfl
      · intro e
        rcases t : (g z).2.2 i with _ | ⟨p₁, p₂⟩
        · rw [t] at e
          simp at e
        · rw [t] at e
          simp only [Option.map_some, Option.some.injEq] at e
          exact ⟨p₂, by rw [e]⟩).mono (by simp [n])
  -- the prototype of the type at a column
  let protoW (i : Fin a) (v : V) : WordBits G (protoCost n b) B
      (fun z => protoAt (w z) (g z).1 ((g z).2.2 i) v) :=
    WordBits.mux (isFirst i v) ((secondW i v).sub (secondC i)) ((firstW i v).sub (firstC i))
      (fun z hz => proto_first w i v z hz) (fun z hz => proto_second w i v z hz)
  -- the prototype at the second label
  let protoD (i : Fin a) : WordBits G (protoAtCost n b) B
      (fun z => protoAt (w z) (g z).1 ((g z).2.2 i) (g z).2.1) :=
    selWord (fun z => (g z).2.1) gb.second
      (fun u z => protoAt (w z) (g z).1 ((g z).2.2 i) u) (protoCost n b) (protoW i)
  -- the prices of a row to the anchor column and to the second label
  let toC (u : V) : WordBits G (selCost n 0) B (fun z => w z u (g z).1) :=
    selWord (fun z => (g z).1) gb.anchor (fun v z => w z u v) 0 (price u)
  let toD (u : V) : WordBits G (selCost n 0) B (fun z => w z u (g z).2.1) :=
    selWord (fun z => (g z).2.1) gb.second (fun v z => w z u v) 0 (price u)
  -- the shift of a row at a type
  let shiftW (u : V) (i : Fin a) : WordBits G (shiftCost n b) B
      (fun z => shiftAt (w z) (g z) u i) :=
    WordBits.mux (Has.input ((gb.anchor u).congr fun z => eq_comm)) ((toD u).sub (protoD i)) (toC u)
      (fun z hz => by unfold shiftAt; rw [ite_eq_left hz])
      (fun z hz => by unfold shiftAt; rw [ite_eq_right hz])
  -- the agreement of a row with a type at a column
  let agree (u : V) (i : Fin a) (v : V) : Has G (agreeCost n b)
      (fun z => agreesAt (w z) (g z) u i v) :=
    ((price u v).equal (b+3) ((shiftW u i).add (protoW i v))
      (fun x => agree_fits (w := w x) (fun u v => (j u v).bound x) (g x) u i v)).convert
        fun z => Iff.rfl
  -- every other retained column agrees
  let row (u : V) (i : Fin a) : Has G (allCost n (agreeCost n b + 2))
      (fun z => ∀ v ∈ members M z, v ≠ u → agreesAt (w z) (g z) u i v) :=
    allMembers h (fun v => fun z => v ≠ u → agreesAt (w z) (g z) u i v) fun v =>
      ((Has.lit G (v ≠ u)).bin (agree u i v) (fun p q => p → q)).mono (by omega)
  -- the type is represented and every other retained column agrees
  let typed (u : V) : Has G (a * (allCost n (agreeCost n b + 2) + 3) + 1)
      (fun z => ∃ i, (g z).2.2 i ≠ none ∧
        ∀ v ∈ members M z, v ≠ u → agreesAt (w z) (g z) u i v) :=
    (any _ fun i => ((Has.input (gb.reps i none)).neg.convert fun z => Iff.rfl).bin (row u i) And).mono
      (Nat.le_of_eq (by simp only [Fintype.card_fin]; ring))
  -- every retained row agrees with some represented type
  have main : Has G (allCost n (a * (allCost n (agreeCost n b + 2) + 3) + 2))
      (fun z => ∀ u ∈ members M z, ∃ i, (g z).2.2 i ≠ none ∧
        ∀ v ∈ members M z, v ≠ u → agreesAt (w z) (g z) u i v) :=
    (allMembers h (fun u => fun z => M u z → ∃ i, (g z).2.2 i ≠ none ∧
      ∀ v ∈ members M z, v ≠ u → agreesAt (w z) (g z) u i v) fun u =>
        ((member h u).bin (typed u) (fun p q => p → q)).mono
          (l := a * (allCost n (agreeCost n b + 2) + 3) + 2) (by omega)).convert fun z => by
      simp only [mem_members]
      constructor
      · intro h' u hu
        exact h' u hu hu
      · intro h' u hu _
        exact h' u hu
  exact main.convert fun z => by
    simp only [agreesAt_iff]

/-- The consistency test rebuilds on any extended bank and any mask bank. -/
def guessCleanTest {w : X → V → V → ℤ} {g : X → Typed.Guess V a} (gb : GuessBits G a g)
    (j : ∀ u v, TableBits G b (fun z => w z u v)) :
    CleanTest G (guessCost (Fintype.card V) a b) (fun z => Typed.Consistent (w z) (g z)) :=
  fun i h => (guessClean (gb.weaken i) (fun u v => (j u v).weaken i) h).convert fun z => by
    simp only [agreesAt_iff]
    exact Iff.rfl

end ATSPCore.Circuit

namespace ATSPCore.Circuit
open Finset Emit

section Domain
variable {V I : Type} {b a : ℕ}

open scoped Classical in
/-- The input cells of a guess: the anchor column, the second label, and the
pair of representatives of each type, indexed by the type. -/
inductive GuessSlot (V : Type) (a : ℕ)
  | anchor (v : V)
  | second (v : V)
  | reps (i : Fin a) (t : Option (V × V))

namespace GuessSlot

/-- The index of a guess cell: the anchor column, the second label, or the
pair of representatives of a type. -/
def toSum : GuessSlot V a → V ⊕ V ⊕ Fin a × Option (V × V)
  | .anchor v => .inl v
  | .second v => .inr (.inl v)
  | .reps i t => .inr (.inr (i, t))

/-- The guess cell of an index. -/
def ofSum : V ⊕ V ⊕ Fin a × Option (V × V) → GuessSlot V a
  | .inl v => .anchor v
  | .inr (.inl v) => .second v
  | .inr (.inr (i, t)) => .reps i t

@[simp] lemma ofSum_toSum (x : GuessSlot V a) : ofSum (toSum x) = x := by
  cases x <;> rfl

/-- A guess cell is its index, so two guess cells are equal exactly when
their indices are. The three instances below are scoped: they serve the
construction model, which needs the guess cells as a finite indexed type,
without changing the decidability instances of the statements about guess
cells elsewhere in the library. -/
def equiv : GuessSlot V a ≃ V ⊕ V ⊕ Fin a × Option (V × V) where
  toFun := toSum
  invFun := ofSum
  left_inv := ofSum_toSum
  right_inv x := by
    cases x with
    | inl v => rfl
    | inr x =>
      cases x with
      | inl v => rfl
      | inr x => cases x; rfl

/-- A guess cell is finite: it is its index. -/
scoped instance [Fintype V] : Fintype (GuessSlot V a) := Fintype.ofEquiv _ equiv.symm

/-- Guess cells are equal exactly when their indices are. -/
scoped instance [DecidableEq V] : DecidableEq (GuessSlot V a) := fun x y =>
  decidable_of_iff _ (show toSum x = toSum y ↔ x = y from equiv.injective.eq_iff)

/-- The number of guess cells: two per label and one per type and option. -/
lemma card [Fintype V] :
    Fintype.card (GuessSlot V a) = 2 * Fintype.card V + a * (Fintype.card V * Fintype.card V + 1) := by
  rw [Fintype.card_congr equiv]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  omega

/-- Guess cells are visited in the order of their indices. -/
scoped instance [Fintype V] [Enum V] : Enum (GuessSlot V a) :=
  ⟨⟨(Enum.items (V ⊕ V ⊕ Fin a × Option (V × V))).map ofSum, fun x =>
    List.mem_map.mpr ⟨toSum x, Enum.full _, ofSum_toSum x⟩, by
    rw [List.length_map, Enum.count, card]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    omega⟩⟩

end GuessSlot

open scoped Classical in
/-- The bits of a guess on its cells. -/
noncomputable def guessBits (g : Typed.Guess V a) : GuessSlot V a → Bool
  | .anchor v => decide (g.1 = v)
  | .second v => decide (g.2.1 = v)
  | .reps i t => decide (g.2.2 i = t)

/-- The domain of the guess engine: an instance, a retained set and a guess. -/
abbrev GuessDom (V I : Type) (b a : ℕ) := Instance V I b × Finset V × Typed.Guess V a

/-- The input pins of the data and of the guess. -/
noncomputable def guessFields (A : Instance V I b) (g : Typed.Guess V a) :
    Address V I b ⊕ GuessSlot V a → Bool :=
  Sum.elim (fields A) (guessBits g)

/-- The input pins: the data, the guess and the retained set. -/
noncomputable def guessLoad (z : GuessDom V I b a) : (Address V I b ⊕ GuessSlot V a) ⊕ V → Bool :=
  Sum.elim (guessFields z.1 z.2.2) (vector z.2.1)

/-- The engine of a guess: the data, the guess and the retained set on its pins. -/
abbrev GuessEngine (V I : Type) (b a : ℕ) := Net ((Address V I b ⊕ GuessSlot V a) ⊕ V) V

/-- The guess of the domain on the given bank. -/
def guessGiven (V I : Type) (b a : ℕ) :
    GuessBits (given (guessLoad (V := V) (I := I) (b := b) (a := a))) a (fun z => z.2.2) where
  anchor u := ⟨.inl (.inr (.anchor u)), by ext z; simp [guessLoad, guessFields, guessBits]⟩
  second u := ⟨.inl (.inr (.second u)), by ext z; simp [guessLoad, guessFields, guessBits]⟩
  reps i t := ⟨.inl (.inr (.reps i t)), by ext z; simp [guessLoad, guessFields, guessBits]⟩

/-- The mask of the domain on the given bank. -/
def guessMask (V I : Type) (b a : ℕ) :
    Into (mask (fun z : GuessDom V I b a => z.2.1))
      (given (guessLoad (V := V) (I := I) (b := b) (a := a))) :=
  fun _ ⟨v, e⟩ => ⟨.inr v, by subst e; ext; simp [guessLoad, vector]⟩

/-- The price digits of the domain on the given bank. -/
def guessPrices (V I : Type) (b a : ℕ) :
    ∀ u v, TableBits (given (guessLoad (V := V) (I := I) (b := b) (a := a))) b
      (fun z : GuessDom V I b a => z.1.w u v) := by
  intro u v
  refine ⟨fun z => z.1.price u v, ?_⟩
  intro i hi
  exact ⟨.inl (.inl (.inl (u, v, ⟨i, Nat.lt_succ_of_le hi⟩))),
    by ext; simp [guessLoad, guessFields, fields]⟩

/-- The obstruction oracle for the guess on its cells: the greedy consistency
witness in the order of `Enum`, generated from the gate constructions for the
agreement test. -/
def guessProgram (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V]
    (b a : ℕ) :=
  oracle_gates (guessCleanTest (w := fun z : GuessDom V I b a => z.1.w) (g := fun z => z.2.2)
    (guessGiven V I b a) (guessPrices V I b a)) (guessMask V I b a)

/-- The typed guess engine reads the price digits, the guess and the retained set. -/
def guessNet (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V]
    (b a : ℕ) : GuessEngine V I b a := (guessProgram V I b a).net

theorem guess_size (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V]
    (b a : ℕ) :
    (guessNet V I b a).ops.length ≤ gOracleCost (Fintype.card V) (guessCost (Fintype.card V) a b) :=
  (guessProgram V I b a).size

variable [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V]

/-- The greedy consistency witness for the deletion order `l`. -/
noncomputable def guessIn (w : V → V → ℤ) (l : List V) (g : Typed.Guess V a) (S : Finset V) :=
  witnessOf (Typed.Consistent w g) l S

/-- The engine returns the greedy consistency witness for the deletion order of `Enum`. -/
theorem guess_run (A : Instance V I b) (g : Typed.Guess V a) (S : Finset V) :
    (guessNet V I b a).run (guessLoad (A, S, g)) = vector (guessIn A.w (Emit.Enum.items V) g S) :=
  funext fun v => Bool.eq_iff_iff.mpr (((guessProgram V I b a).compiled (A, S, g) v).trans (by
    dsimp only
    rw [members_of]
    exact (vector_iff _ _).symm))

/-- The engine serves its greedy witness: it reports it for every retained set. -/
theorem guess_serves (A : Instance V I b) (g : Typed.Guess V a) :
    Serves (guessNet V I b a) (guessFields A g) (guessIn A.w (Emit.Enum.items V) g) :=
  guess_run A g

end Domain

end ATSPCore.Circuit

namespace ATSPCore.Meter.Poly
open Circuit
variable {X : Type} {s n a b k l r : X → ℕ}

lemma sel (hr : Poly s r) (hk : Poly s k) : Poly s (fun x => selCost (r x) (k x)) := by
  unfold selCost
  with_reducible repeat' first | assumption | apply c | apply add | apply mul

lemma sub (hn : Poly s n) (h1 : Poly s k) (h2 : Poly s l) :
    Poly s (fun x => subCost (n x) (k x) (l x)) := by
  unfold subCost
  with_reducible repeat' first | assumption | apply c | apply add | apply adder

lemma mux (h1 : Poly s k) (h2 : Poly s l) (h3 : Poly s r) :
    Poly s (fun x => muxCost (k x) (l x) (r x)) := by
  unfold muxCost
  with_reducible repeat' first | assumption | apply c | apply add | apply mul

/-- The gate count of the consistency test is a polynomial expression of the
label count, the type count and the price width. -/
lemma guess (hn : Poly s n) (ha : Poly s a) (hb : Poly s b) :
    Poly s (fun x => guessCost (n x) (a x) (b x)) := by
  simp only [guessCost, allCost, agreeCost, wordEqCost, shiftCost, protoAtCost, protoCost,
    muxCost, repAtCost, repCost, selCost, subCost, addCost]
  with_reducible repeat' first | assumption | apply c | apply add | apply mul

/-- One exponent bounds the gate count of the consistency test for every label count,
type count and width below `N`. -/
theorem guess_poly :
    ∃ e : ℕ, ∀ n a b N : ℕ, n ≤ N → a ≤ N → b ≤ N → guessCost n a b ≤ (N+2)^e := by
  let s : ℕ × ℕ × ℕ → ℕ := fun x => max x.1 (max x.2.1 x.2.2)
  have hn : Poly s (fun x : ℕ × ℕ × ℕ => x.1) := Poly.input (fun x => le_max_left ..)
  have ha : Poly s (fun x : ℕ × ℕ × ℕ => x.2.1) :=
    Poly.input (fun x => le_trans (le_max_left ..) (le_max_right ..))
  have hb : Poly s (fun x : ℕ × ℕ × ℕ => x.2.2) :=
    Poly.input (fun x => le_trans (le_max_right ..) (le_max_right ..))
  obtain ⟨e, le⟩ := guess hn ha hb
  refine ⟨e, fun n a b N hn' ha' hb' => ?_⟩
  exact (le (n, a, b)).trans (Nat.pow_le_pow_left (by simpa [s] using max_le hn' (max_le ha' hb')) e)

end ATSPCore.Meter.Poly
