import MathProofs.ATSPCore.TypedGates
import MathProofs.ATSPCore.TypedSmall
import MathProofs.ATSPCore.RecognizeBits
import MathProofs.ATSPCore.PolyArithmetic

/-! The candidate test on bits. A candidate enters the bank as one wire per
position and label and one wire per position and type. Its set and its type
wires are disjunctions over the positions. Its positions are distinct when no
two of them share a label, and its set is clear for its same-type relation
when no four or three labels of the set violate a rectangle or a triangle:
the rows differ in type, a label condition fails, or the two sums of the
prices agree. The program first computes the set and the type wires, then the
two tests from them. The cleanness test for a same-type relation rebuilds on
any extended bank and mask bank. -/
namespace ATSPCore.Circuit
open Finset Emit

variable {X : Type} {G : Bank X} {b c : ℕ} {V : Type}

section Same
variable [DecidableEq V]

/-- No violated rectangle for the same-type relation `σ`: the rows differ in
type, a label condition fails, or the crossed sums agree. -/
def noRectS (σ : X → V → V → Prop) (w : X → V → V → ℤ) (u u' v v' : V) : Wire X :=
  fun x => ¬ σ x u u' ∨ u = u' ∨ u = v ∨ u = v' ∨ u' = v ∨ u' = v' ∨ v = v' ∨
    w x u v + w x u' v' = w x u v' + w x u' v

/-- No violated triangle for the same-type relation `σ`: two of the labels
differ in type, a label condition fails, or the directed sums agree. -/
def noTriS (σ : X → V → V → Prop) (w : X → V → V → ℤ) (x y z : V) : Wire X :=
  fun a => ¬ σ a x y ∨ ¬ σ a x z ∨ x = y ∨ x = z ∨ y = z ∨
    w a x y + w a y z + w a z x = w a x z + w a z y + w a y x

/-- The gate budget of the rectangle test given same-type wires of cost `c`. -/
def rectSCost (c b : ℕ) := c + pairEqCost b + 4

/-- The gate budget of the triangle test given same-type wires of cost `c`. -/
def triSCost (c b : ℕ) := 2 * c + tripleEqCost b + 6

/-- The gate budget of the cleanness test for a same-type relation of cost `c`. -/
def sameCost (n c b : ℕ) :=
  allCost n (allCost n (allCost n (allCost n (rectSCost c b)))) +
    allCost n (allCost n (allCost n (triSCost c b))) + 1

lemma noRectS_iff (σ : X → V → V → Prop) (w : X → V → V → ℤ) (u u' v v' : V) (x : X) :
    noRectS σ w u u' v v' x ↔ ¬ Typed.RectS (w x) (σ x) u u' v v' := by
  simp only [noRectS, Typed.RectS]
  tauto

lemma noTriS_iff (σ : X → V → V → Prop) (w : X → V → V → ℤ) (x y z : V) (a : X) :
    noTriS σ w x y z a ↔ ¬ Typed.TriS (w a) (σ a) x y z := by
  simp only [noTriS, Typed.TriS]
  tauto

/-- Cleanness for a same-type relation on the price digits, from a program for
"two labels are of one type". -/
def sameClean [Fintype V] [Enum V] (σ : X → V → V → Prop) (same : ∀ u u', Has G c (fun x => σ x u u'))
    (w : X → V → V → ℤ) (j : ∀ u v, TableBits G b (fun x => w x u v))
    {M : V → Wire X} (h : Into (Bank.of M) G) :
    Has G (sameCost (Fintype.card V) c b) (fun x => Typed.ClearS (w x) (σ x) (members M x)) := by
  let rectangle (q : V × V × V × V) :
      Has G (rectSCost c b) (fun x => noRectS σ w q.1 q.2.1 q.2.2.1 q.2.2.2 x) := by
    have ne : Has G (c+1) (fun x => ¬ σ x q.1 q.2.1) := (same q.1 q.2.1).neg
    have lab : Has G 1 (fun x => q.1 = q.2.1 ∨ q.1 = q.2.2.1 ∨ q.1 = q.2.2.2 ∨
      q.2.1 = q.2.2.1 ∨ q.2.1 = q.2.2.2 ∨ q.2.2.1 = q.2.2.2) := Has.lit G _
    have eq : Has G (pairEqCost b) (fun x => w x q.1 q.2.2.1 + w x q.2.1 q.2.2.2 =
      w x q.1 q.2.2.2 + w x q.2.1 q.2.2.1) := rectEq w j q
    refine Has.mono (((ne.bin lab Or).bin eq Or).convert ?_) ?_
    · intro x
      simp only [noRectS, or_assoc]
    · unfold rectSCost
      omega
  let triangle (q : V × V × V) :
      Has G (triSCost c b) (fun x => noTriS σ w q.1 q.2.1 q.2.2 x) := by
    have ne1 : Has G (c+1) (fun x => ¬ σ x q.1 q.2.1) := (same q.1 q.2.1).neg
    have ne2 : Has G (c+1) (fun x => ¬ σ x q.1 q.2.2) := (same q.1 q.2.2).neg
    have lab : Has G 1 (fun x => q.1 = q.2.1 ∨ q.1 = q.2.2 ∨ q.2.1 = q.2.2) := Has.lit G _
    have eq : Has G (tripleEqCost b) (fun x => w x q.1 q.2.1 + w x q.2.1 q.2.2 + w x q.2.2 q.1 =
      w x q.1 q.2.2 + w x q.2.2 q.2.1 + w x q.2.1 q.1) := triEq w j q
    refine Has.mono ((((ne1.bin ne2 Or).bin lab Or).bin eq Or).convert ?_) ?_
    · intro x
      simp only [noTriS, or_assoc]
    · unfold triSCost
      omega
  have first : Has G (allCost (Fintype.card V) (allCost (Fintype.card V) (allCost (Fintype.card V)
        (allCost (Fintype.card V) (rectSCost c b)))))
      (fun a => ∀ u ∈ members M a, ∀ u' ∈ members M a, ∀ v ∈ members M a, ∀ v' ∈ members M a,
        noRectS σ w u u' v v' a) :=
    allMembers h _ fun u => allMembers h _ fun u' => allMembers h _ fun v =>
      allMembers h _ fun v' => rectangle (u,u',v,v')
  have second : Has G (allCost (Fintype.card V) (allCost (Fintype.card V)
        (allCost (Fintype.card V) (triSCost c b))))
      (fun a => ∀ x ∈ members M a, ∀ y ∈ members M a, ∀ z ∈ members M a, noTriS σ w x y z a) :=
    allMembers h _ fun x => allMembers h _ fun y => allMembers h _ fun z => triangle (x,y,z)
  have cost : allCost (Fintype.card V) (allCost (Fintype.card V) (allCost (Fintype.card V)
      (allCost (Fintype.card V) (rectSCost c b)))) +
      allCost (Fintype.card V) (allCost (Fintype.card V) (allCost (Fintype.card V)
        (triSCost c b))) + 1 ≤ sameCost (Fintype.card V) c b := by
    unfold sameCost
    omega
  have both : Has G (allCost (Fintype.card V) (allCost (Fintype.card V) (allCost (Fintype.card V)
      (allCost (Fintype.card V) (rectSCost c b)))) +
      allCost (Fintype.card V) (allCost (Fintype.card V) (allCost (Fintype.card V)
        (triSCost c b))) + 1)
      (fun a => Typed.ClearS (w a) (σ a) (members M a)) :=
    (first.bin second And).convert fun a => by
      simp only [Typed.ClearS, ← noRectS_iff, ← noTriS_iff]
  exact both.mono cost

/-- The cleanness test for a same-type relation rebuilds on any extended bank and
any mask bank. -/
def sameCleanTest [Fintype V] [Enum V] (σ : X → V → V → Prop) (same : ∀ u u', Has G c (fun x => σ x u u'))
    (w : X → V → V → ℤ) (j : ∀ u v, TableBits G b (fun x => w x u v)) :
    CleanTest G (sameCost (Fintype.card V) c b) (fun x => Typed.ClearS (w x) (σ x)) :=
  fun i h => sameClean σ (fun u u' => (same u u').weaken i) w (fun u v => (j u v).weaken i) h

end Same

/-! ### The candidate program -/

section Candidate
variable {V I : Type} {b k a : ℕ}

/-- A candidate: an instance, `k` positions and one type per position. -/
abbrev Cand (V I : Type) (b k a : ℕ) := Instance V I b × (Fin k → V) × (Fin k → Fin a)

/-- The input pins of a candidate: the data, the positions and the types. -/
abbrev CandPin (V I : Type) (b k a : ℕ) := Address V I b ⊕ (Fin k × V) ⊕ (Fin k × Fin a)

/-- The outputs of the candidate program: the set, the distinctness and the cleanness. -/
abbrev CandOut (V : Type) := V ⊕ Unit ⊕ Unit

open scoped Classical in
/-- The bits of a candidate on its pins. -/
noncomputable def candLoad (z : Cand V I b k a) : CandPin V I b k a → Bool :=
  Sum.elim (fields z.1) (Sum.elim (fun (i,v) => decide (z.2.1 i = v)) (fun (i,t) => decide (z.2.2 i = t)))

/-- The positions of the candidate on the given bank. -/
def posGiven (V I : Type) (b k a : ℕ) (i : Fin k) (v : V) :
    (given (candLoad (V := V) (I := I) (b := b) (k := k) (a := a))).At
      (fun z : Cand V I b k a => z.2.1 i = v) :=
  ⟨.inr (.inl (i, v)), by ext z; simp [candLoad]⟩

/-- The types of the candidate on the given bank. -/
def tyGiven (V I : Type) (b k a : ℕ) (i : Fin k) (t : Fin a) :
    (given (candLoad (V := V) (I := I) (b := b) (k := k) (a := a))).At
      (fun z : Cand V I b k a => z.2.2 i = t) :=
  ⟨.inr (.inr (i, t)), by ext z; simp [candLoad]⟩

/-- The price digits of the candidate on the given bank. -/
def candPrices (V I : Type) (b k a : ℕ) :
    ∀ u v, TableBits (given (candLoad (V := V) (I := I) (b := b) (k := k) (a := a))) b
      (fun z : Cand V I b k a => z.1.w u v) := by
  intro u v
  refine ⟨fun z => z.1.price u v, ?_⟩
  intro i hi
  exact ⟨.inl (.inl (u, v, ⟨i, Nat.lt_succ_of_le hi⟩)), by ext; simp [candLoad, fields]⟩

/-- The set wire of a label of a candidate. -/
def candSetWire (V I : Type) (b k a : ℕ) [DecidableEq V] (v : V) (z : Cand V I b k a) : Prop :=
  v ∈ Typed.candSet z.2.1

/-- The type wire of a label and a type of a candidate. -/
def candTypeWire (V I : Type) (b k a : ℕ) (v : V) (t : Fin a) (z : Cand V I b k a) : Prop :=
  ∃ i, z.2.1 i = v ∧ z.2.2 i = t

/-- The gate budget of the set of a candidate: one disjunction over the positions
per label. -/
def candSetCost (n k : ℕ) := n * (k + 1)

/-- The set of a candidate: one wire per label, set where some position is the label. -/
def candSetWires (V I : Type) [Fintype V] [Enum V] [DecidableEq V] (b k a : ℕ) :
    Makes (given (candLoad (V := V) (I := I) (b := b) (k := k) (a := a)))
      (candSetCost (Fintype.card V) k) (Bank.of (candSetWire V I b k a)) :=
  ((make _ fun (v : V) => (any (fun i : Fin k => fun z : Cand V I b k a => z.2.1 i = v)
    (fun i => Has.input (posGiven V I b k a i v))).convert
    (fun z => (Typed.mem_candSet).symm)).mono
    (by simp only [Fintype.card_fin, candSetCost]
        ring_nf
        exact le_rfl))

/-- The gate budget of the type wires of a candidate: one disjunction over the
positions per label and type. -/
def candTypeCost (n k a : ℕ) := n * a * (2 * k + 1)

/-- The type wires of a candidate: one wire per label and type, set where a
position is the label and has the type. -/
def candTypeWires (V I : Type) [Fintype V] [Enum V] [DecidableEq V] (b k a : ℕ) :
    Makes (given (candLoad (V := V) (I := I) (b := b) (k := k) (a := a)))
      (candTypeCost (Fintype.card V) k a)
      (Bank.of fun (p : V × Fin a) => candTypeWire V I b k a p.1 p.2) :=
  ((make _ fun (p : V × Fin a) => (any (fun i : Fin k => fun z : Cand V I b k a =>
      z.2.1 i = p.1 ∧ z.2.2 i = p.2)
    (fun i => (Has.input (posGiven V I b k a i p.1)).bin (Has.input (tyGiven V I b k a i p.2)) And))).mono
    (by simp only [Fintype.card_prod, Fintype.card_fin, candTypeCost]
        ring_nf
        exact le_rfl))

/-- The gate budget of the base program. -/
def candBaseCost (n k a : ℕ) := candSetCost n k + candTypeCost n k a

/-- The base program of a candidate: its set and its type wires. -/
def candBase (V I : Type) [Fintype V] [Enum V] [DecidableEq V] (b k a : ℕ) :
    Makes (given (candLoad (V := V) (I := I) (b := b) (k := k) (a := a)))
      (candBaseCost (Fintype.card V) k a)
      (Bank.of (candSetWire V I b k a) ∪ Bank.of fun (p : V × Fin a) => candTypeWire V I b k a p.1 p.2) :=
  (candSetWires V I b k a).pair (candTypeWires V I b k a)

/-- The bank after the base program: the pins with the set and the type wires. -/
def candBank (V I : Type) (b k a : ℕ) [DecidableEq V] : Bank (Cand V I b k a) :=
  given (candLoad (V := V) (I := I) (b := b) (k := k) (a := a)) ∪
    (Bank.of (candSetWire V I b k a) ∪ Bank.of fun (p : V × Fin a) => candTypeWire V I b k a p.1 p.2)

/-- The set wires of the base program are located in the bank after it. -/
def candSetInto (V I : Type) (b k a : ℕ) [DecidableEq V] :
    Into (Bank.of (candSetWire V I b k a)) (candBank V I b k a) :=
  Into.left.trans (Into.right (G := given (candLoad (V := V) (I := I) (b := b) (k := k) (a := a))))

/-- The same-type relation of a candidate through its type wires: two labels are two
positions of one type. -/
def candSameRel (V I : Type) (b k a : ℕ) (z : Cand V I b k a) : V → V → Prop :=
  Typed.sameOf fun v t => candTypeWire V I b k a v t z

/-- The gate budget of the distinctness of the positions: for each two positions,
the negation of a disjunction over the labels, in a disjunction with a literal. -/
def distinctCost (n k : ℕ) := k * k * (2 * n + 6) + 2

/-- The positions of a candidate are distinct: no two of them share a label. -/
def candDistinct (V I : Type) [Fintype V] [Enum V] [DecidableEq V] (b k a : ℕ) :
    Has (given (candLoad (V := V) (I := I) (b := b) (k := k) (a := a))) (distinctCost (Fintype.card V) k)
      (fun z : Cand V I b k a => Function.Injective z.2.1) := by
  have same (p : Fin k × Fin k) :
      Has _ (Fintype.card V * 2 + 1)
        (fun z : Cand V I b k a => ∃ v : V, z.2.1 p.1 = v ∧ z.2.1 p.2 = v) :=
    any (fun v : V => fun z : Cand V I b k a => z.2.1 p.1 = v ∧ z.2.1 p.2 = v)
      (fun v => (Has.input (posGiven V I b k a p.1 v)).bin (Has.input (posGiven V I b k a p.2 v)) And)
  have pair (p : Fin k × Fin k) :
      Has _ (Fintype.card V * 2 + 4)
        (fun z : Cand V I b k a => z.2.1 p.1 = z.2.1 p.2 → p.1 = p.2) :=
    (((same p).neg).bin (Has.lit _ (p.1 = p.2)) Or).convert (fun z => by
      constructor
      · rintro (h | e) h'
        · exact (h ⟨z.2.1 p.2, h', rfl⟩).elim
        · exact e
      · intro h
        by_cases e : p.1 = p.2
        · exact Or.inr e
        · refine Or.inl fun hc => e (h ?_)
          obtain ⟨v, e1, e2⟩ := hc
          exact e1.trans e2.symm)
  have everyPair : Has _ (Fintype.card (Fin k × Fin k) * (Fintype.card V * 2 + 4 + 2) + 2)
      (fun z : Cand V I b k a => ∀ p : Fin k × Fin k, z.2.1 p.1 = z.2.1 p.2 → p.1 = p.2) :=
    every _ pair
  refine (everyPair.mono ?_).convert (fun z => ⟨fun h i j => h (i, j), fun h p => @h p.1 p.2⟩)
  simp only [Fintype.card_prod, Fintype.card_fin, distinctCost]
  ring_nf
  exact le_rfl

/-- The type wire of a label and a type on the bank after the base program. -/
def typeGiven (V I : Type) (b k a : ℕ) [DecidableEq V] (u : V) (t : Fin a) :
    (candBank V I b k a).At (candTypeWire V I b k a u t) :=
  ⟨Sum.inr (Sum.inr (u, t)), rfl⟩

/-- The members of the set wires of a candidate are its set. -/
lemma members_candSetWire (V I : Type) (b k a : ℕ) [Fintype V] [DecidableEq V] (z : Cand V I b k a) :
    members (candSetWire V I b k a) z = Typed.candSet z.2.1 :=
  members_of _ _

/-- Two labels of one type: a type of both, from the type wires of the base program. -/
def candSame (V I : Type) [DecidableEq V] (b k a : ℕ) (u u' : V) :
    Has (candBank V I b k a) (2 * a + 1)
      (fun z : Cand V I b k a => candSameRel V I b k a z u u') :=
  (any (fun t : Fin a => fun z : Cand V I b k a =>
    candTypeWire V I b k a u t z ∧ candTypeWire V I b k a u' t z)
    (fun t => (Has.input (typeGiven V I b k a u t)).bin (Has.input (typeGiven V I b k a u' t)) And)).mono
    (by simp only [Fintype.card_fin]
        omega)

/-- The candidate's set is clear for its same-type relation. -/
def candClear (V I : Type) [Fintype V] [Enum V] [DecidableEq V] (b k a : ℕ) :
    Has (candBank V I b k a) (sameCost (Fintype.card V) (2 * a + 1) b)
      (fun z : Cand V I b k a => Typed.ClearS z.1.w (candSameRel V I b k a z) (Typed.candSet z.2.1)) :=
  (sameClean (candSameRel V I b k a) (candSame V I b k a) (fun z => z.1.w)
    (fun u v => (candPrices V I b k a u v).weaken Into.left) (candSetInto V I b k a)).convert
    (fun z => by rw [members_candSetWire V I b k a])

/-- The wire of an output of the candidate program. -/
def candOutWire (V I : Type) (b k a : ℕ) [DecidableEq V] (o : CandOut V) (z : Cand V I b k a) : Prop :=
  match o with
  | .inl v => candSetWire V I b k a v z
  | .inr (.inl _) => Function.Injective z.2.1
  | .inr (.inr _) => Typed.ClearS z.1.w (candSameRel V I b k a z) (Typed.candSet z.2.1)

/-- The bank of the candidate program's raw outputs: the bank after the base program
with the two tests. -/
def candRawBank (V I : Type) (b k a : ℕ) [DecidableEq V] : Bank (Cand V I b k a) :=
  candBank V I b k a ∪ ({fun z : Cand V I b k a => Function.Injective z.2.1} ∪
    {fun z : Cand V I b k a => Typed.ClearS z.1.w (candSameRel V I b k a z) (Typed.candSet z.2.1)})

/-- The outputs of the candidate program among its raw outputs. -/
def candOutInto (V I : Type) (b k a : ℕ) [DecidableEq V] :
    Into (Bank.of (candOutWire V I b k a)) (candRawBank V I b k a) := by
  intro p h
  obtain ⟨o, rfl⟩ := h
  cases o with
  | inl v => exact ⟨Sum.inl (Sum.inr (Sum.inl v)), rfl⟩
  | inr o' =>
    cases o' with
    | inl _ => exact ⟨Sum.inr (Sum.inl ()), rfl⟩
    | inr _ => exact ⟨Sum.inr (Sum.inr ()), rfl⟩

/-- The gate budget of the candidate test program. -/
def candCost (n k a b : ℕ) := candBaseCost n k a + distinctCost n k + sameCost n (2 * a + 1) b

/-- The candidate test program: the set and the type wires, then the distinctness
of the positions and the cleanness of the set from them. -/
def candProgram (V I : Type) [Fintype V] [Enum V] [DecidableEq V] (b k a : ℕ) :
    Makes (given (candLoad (V := V) (I := I) (b := b) (k := k) (a := a)))
      (candCost (Fintype.card V) k a b) (Bank.of (candOutWire V I b k a)) :=
  (((candBase V I b k a).chain (((candDistinct V I b k a).weaken Into.left).pair
    (candClear V I b k a)).both).out (candOutInto V I b k a)).mono (by unfold candCost; omega)

/-- The candidate program reads the data, the positions and the types. -/
def candNet (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [DecidableEq V] (b k a : ℕ) :
    Net (CandPin V I b k a) (CandOut V) := (candProgram V I b k a).net

theorem cand_size (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [DecidableEq V] (b k a : ℕ) :
    (candNet V I b k a).ops.length ≤ candCost (Fintype.card V) k a b :=
  (candProgram V I b k a).size

variable [Fintype V] [Fintype I] [Enum V] [DecidableEq V]

/-- The set wire of a label holds exactly for the members of the candidate's set. -/
lemma cand_compiled_set (z : Cand V I b k a) (v : V) :
    (candNet V I b k a).run (candLoad z) (.inl v) = true ↔ v ∈ Typed.candSet z.2.1 :=
  (candProgram V I b k a).compiled z _

/-- The distinctness wire holds exactly when the positions are distinct. -/
lemma cand_compiled_distinct (z : Cand V I b k a) :
    (candNet V I b k a).run (candLoad z) (.inr (.inl ())) = true ↔ Function.Injective z.2.1 :=
  (candProgram V I b k a).compiled z _

/-- The cleanness wire holds exactly when the candidate's set is clear for its
same-type relation. -/
lemma cand_compiled_clear (z : Cand V I b k a) :
    (candNet V I b k a).run (candLoad z) (.inr (.inr ())) = true ↔
      Typed.ClearS z.1.w (candSameRel V I b k a z) (Typed.candSet z.2.1) :=
  (candProgram V I b k a).compiled z _

/-- The cleanness wire of a candidate given as positions and types: it holds exactly when
the candidate's set is clear for its same-type relation. -/
lemma cand_compiled_clear' (A : Instance V I b) (pos : Fin k → V) (ty : Fin k → Fin a) :
    (candNet V I b k a).run (candLoad (A, pos, ty)) (.inr (.inr ())) = true ↔
      Typed.ClearS A.w (Typed.SameType pos ty) (Typed.candSet pos) :=
  (cand_compiled_clear (A, pos, ty)).trans (Typed.clearS_sameOf (w := A.w) pos ty (Typed.candSet pos))

/-- The set wire of a label is the label's membership bit. -/
lemma cand_run_set (z : Cand V I b k a) (v : V) :
    (candNet V I b k a).run (candLoad z) (.inl v) = decide (v ∈ Typed.candSet z.2.1) := by
  cases h : (candNet V I b k a).run (candLoad z) (.inl v) with
  | true => exact (decide_eq_true_iff.mpr ((cand_compiled_set z v).mp h)).symm
  | false =>
      exact (@decide_eq_false _ _ fun hc => Bool.noConfusion (((cand_compiled_set z v).mpr hc).symm.trans h)).symm

end Candidate

end ATSPCore.Circuit

namespace ATSPCore.Meter.Poly
open Circuit
variable {X : Type} {s n d k a b : X → ℕ}

/-- The cleanness test for a same-type relation is a polynomial expression of the
label count, the cost of the same-type wires and the price width. -/
lemma same (hn : Poly s n) (hd : Poly s d) (hb : Poly s b) :
    Poly s (fun x => sameCost (n x) (d x) (b x)) := by
  simp only [sameCost, allCost, rectSCost, triSCost, pairEqCost, tripleEqCost, wordEqCost, sum2,
    sum3, addCost]
  with_reducible repeat' first | assumption | apply c | apply add | apply mul

/-- The gate count of the candidate test is a polynomial expression of the label
count, the position count, the type count and the price width. -/
lemma cand (hn : Poly s n) (hk : Poly s k) (ha : Poly s a) (hb : Poly s b) :
    Poly s (fun x => candCost (n x) (k x) (a x) (b x)) := by
  simp only [candCost, candBaseCost, candSetCost, candTypeCost, distinctCost, sameCost, allCost,
    rectSCost, triSCost, pairEqCost, tripleEqCost, wordEqCost, sum2, sum3, addCost]
  with_reducible repeat' first | assumption | apply c | apply add | apply mul

/-- One exponent bounds the gate count of the candidate test for every label count,
position count, type count and width below `N`. -/
theorem cand_poly :
    ∃ e : ℕ, ∀ n k a b N : ℕ, n ≤ N → k ≤ N → a ≤ N → b ≤ N → candCost n k a b ≤ (N+2)^e := by
  let s : ℕ × ℕ × ℕ × ℕ → ℕ := fun x => max x.1 (max x.2.1 (max x.2.2.1 x.2.2.2))
  have hn : Poly s (fun x : ℕ × ℕ × ℕ × ℕ => x.1) := Poly.input (fun x => le_max_left ..)
  have hk : Poly s (fun x : ℕ × ℕ × ℕ × ℕ => x.2.1) :=
    Poly.input (fun x => le_trans (le_max_left ..) (le_max_right ..))
  have ha : Poly s (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1) :=
    Poly.input (fun x => le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_max_right ..)))
  have hb : Poly s (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2) :=
    Poly.input (fun x => le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_right ..)))
  obtain ⟨e, le⟩ := cand hn hk ha hb
  refine ⟨e, fun n k a b N hn' hk' ha' hb' => ?_⟩
  exact (le (n, k, a, b)).trans
    (Nat.pow_le_pow_left (by simpa [s] using max_le hn' (max_le hk' (max_le ha' hb'))) e)

end ATSPCore.Meter.Poly
