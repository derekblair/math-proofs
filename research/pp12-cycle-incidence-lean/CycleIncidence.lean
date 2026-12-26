import Std

namespace CycleIncidence
universe u v
variable {R : Type u} {C : Type v}

/-- A column with at most two occurrences, retaining multiplicities. -/
inductive Column (R : Type u) where
  | unused
  | single (r : R)
  | shared (r s : R)

def occurrences : Column R → List R
  | .unused => []
  | .single r => [r]
  | .shared r s => [r, s]

def eval (b : R → Bool) : Column R → Bool
  | .unused => false
  | .single r => b r
  | .shared r s => Bool.xor (b r) (b s)

theorem eval_eq_fold (b : R → Bool) (c : Column R) :
    eval b c = (occurrences c).foldl (fun acc r => Bool.xor acc (b r)) false := by
  cases c <;> simp [eval, occurrences]

/-- Lists certify the at-most-two hypothesis without imposing order on the graph. -/
def ofOccurrences : (rs : List R) → rs.length ≤ 2 → Column R
  | [], _ => .unused
  | [r], _ => .single r
  | [r,s], _ => .shared r s
  | _ :: _ :: _ :: rs, h => by simp at h

theorem occurrences_ofOccurrences (rs : List R) (h : rs.length ≤ 2) :
    occurrences (ofOccurrences rs h) = rs := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    cases rs with
    | nil => rfl
    | cons s rs =>
      cases rs with
      | nil => rfl
      | cons t rs => simp at h

def Anchored (columns : C → Column R) (r : R) : Prop :=
  ∃ c, columns c = .single r

def Adjacent (columns : C → Column R) (r s : R) : Prop :=
  ∃ c, columns c = .shared r s ∨ columns c = .shared s r

def Dependency (columns : C → Column R) (b : R → Bool) : Prop :=
  ∀ c, eval b (columns c) = false

private theorem xor_eq_false_iff (b d : Bool) : Bool.xor b d = false ↔ b = d := by
  cases b <;> cases d <;> decide

theorem dependency_iff_local (columns : C → Column R) (b : R → Bool) :
    Dependency columns b ↔
      (∀ r, Anchored columns r → b r = false) ∧
      (∀ r s, Adjacent columns r s → b r = b s) := by
  constructor
  · intro h
    constructor
    · rintro r ⟨c, hc⟩
      have he := h c
      simpa [hc, eval] using he
    · rintro r s ⟨c, hc | hc⟩
      · have he : Bool.xor (b r) (b s) = false := by
          simpa [hc, eval] using h c
        exact (xor_eq_false_iff _ _).mp he
      · have he : Bool.xor (b s) (b r) = false := by
          simpa [hc, eval] using h c
        exact ((xor_eq_false_iff _ _).mp he).symm
  · rintro ⟨ha, hs⟩ c
    cases hc : columns c with
    | unused => rfl
    | single r => exact ha r ⟨c, hc⟩
    | shared r s => exact (xor_eq_false_iff _ _).mpr (hs r s ⟨c, Or.inl hc⟩)

/-- Finite paths, including the empty path.  Repeated vertices are allowed. -/
inductive Connected (columns : C → Column R) : R → R → Prop where
  | refl (r : R) : Connected columns r r
  | step {r s t : R} : Adjacent columns r s → Connected columns s t →
      Connected columns r t

theorem connected_trans {columns : C → Column R} {r s t : R}
    (a : Connected columns r s) (b : Connected columns s t) :
    Connected columns r t := by
  induction a with
  | refl => exact b
  | step e _ ih => exact .step e (ih b)

theorem connected_symm {columns : C → Column R} {r s : R}
    (h : Connected columns r s) : Connected columns s r := by
  induction h with
  | refl => exact .refl _
  | step e _ ih =>
    obtain ⟨c, hc⟩ := e
    exact connected_trans ih (.step ⟨c, hc.symm⟩ (.refl _))

theorem connected_eq {columns : C → Column R} {b : R → Bool}
    (h : Dependency columns b) {r s : R} (p : Connected columns r s) :
    b r = b s := by
  have hLocal := ((dependency_iff_local columns b).mp h).2
  induction p with
  | refl => rfl
  | step e _ ih => exact (hLocal _ _ e).trans ih

def InAnchoredComponent (columns : C → Column R) (r : R) : Prop :=
  ∃ a, Anchored columns a ∧ Connected columns r a

theorem anchored_component_zero {columns : C → Column R} {b : R → Bool}
    (h : Dependency columns b) {r : R} (hr : InAnchoredComponent columns r) :
    b r = false := by
  obtain ⟨a, ha, hp⟩ := hr
  exact (connected_eq h hp).trans (((dependency_iff_local columns b).mp h).1 a ha)

theorem dependency_iff_components (columns : C → Column R) (b : R → Bool) :
    Dependency columns b ↔
      (∀ r, InAnchoredComponent columns r → b r = false) ∧
      (∀ r s, Connected columns r s → b r = b s) := by
  constructor
  · intro h
    exact ⟨fun _ hr => anchored_component_zero h hr,
      fun _ _ hp => connected_eq h hp⟩
  · rintro ⟨ha, hcon⟩
    apply (dependency_iff_local columns b).mpr
    exact ⟨fun r hr => ha r ⟨r, hr, .refl r⟩,
      fun r s e => hcon r s (.step e (.refl s))⟩


/-- The cycle graph component setoid, before any finite enumeration. -/
def rowSetoid (columns : C → Column R) : Setoid R where
  r := Connected columns
  iseqv := ⟨Connected.refl, connected_symm, connected_trans⟩

abbrev Component (columns : C → Column R) := Quotient (rowSetoid columns)

abbrev component (columns : C → Column R) (r : R) : Component columns :=
  Quotient.mk _ r

def MarkedComponent (columns : C → Column R) (q : Component columns) : Prop :=
  ∃ r, Anchored columns r ∧ component columns r = q

theorem marked_iff_anchored (columns : C → Column R) (r : R) :
    MarkedComponent columns (component columns r) ↔ InAnchoredComponent columns r := by
  constructor
  · rintro ⟨a, ha, hq⟩
    exact ⟨a, ha, connected_symm (Quotient.exact hq)⟩
  · rintro ⟨a, ha, hp⟩
    exact ⟨a, ha, Quotient.sound (connected_symm hp)⟩

abbrev FreeComponent (columns : C → Column R) :=
  {q : Component columns // ¬ MarkedComponent columns q}

def pack (columns : C → Column R) (b : R → Bool) (hb : Dependency columns b) :
    FreeComponent columns → Bool :=
  fun c => Quotient.lift b (fun _ _ h => connected_eq hb h) c.val

noncomputable def unpack (columns : C → Column R)
    (f : FreeComponent columns → Bool) (r : R) : Bool := by
  classical
  exact if h : MarkedComponent columns (component columns r) then false
  else f ⟨component columns r, h⟩

theorem unpack_dependency (columns : C → Column R)
    (f : FreeComponent columns → Bool) : Dependency columns (unpack columns f) := by
  apply (dependency_iff_components columns _).mpr
  constructor
  · intro r hr
    have hm := (marked_iff_anchored columns r).mpr hr
    simp only [unpack, dite_eq_left hm]
  · intro r s hp
    have he : component columns r = component columns s := Quotient.sound hp
    unfold unpack
    rw [he]

theorem unpack_pack (columns : C → Column R) (b : R → Bool)
    (hb : Dependency columns b) (r : R) :
    unpack columns (pack columns b hb) r = b r := by
  classical
  by_cases h : MarkedComponent columns (component columns r)
  · rw [unpack, dite_eq_left h]
    exact (anchored_component_zero hb ((marked_iff_anchored columns r).mp h)).symm
  · rw [unpack, dite_eq_right h]
    rfl

theorem pack_unpack (columns : C → Column R) (f : FreeComponent columns → Bool)
    (q : FreeComponent columns) :
    pack columns (unpack columns f) (unpack_dependency columns f) q = f q := by
  obtain ⟨q, hq⟩ := q
  induction q using Quotient.ind with
  | _ r =>
    change unpack columns f r = f ⟨component columns r, hq⟩
    rw [unpack, dite_eq_right hq]

#print axioms marked_iff_anchored
#print axioms unpack_dependency
#print axioms unpack_pack
#print axioms pack_unpack

#print axioms eval_eq_fold
#print axioms occurrences_ofOccurrences
#print axioms dependency_iff_local
#print axioms connected_trans
#print axioms connected_symm
#print axioms connected_eq
#print axioms anchored_component_zero
#print axioms dependency_iff_components


/-- The transposed system: a column vector toggles its incident rows. -/
abbrev Bits (R : Type u) := R → Bool

def zeroVec : Bits R := fun _ => false

def addVec (f g : Bits R) : Bits R := fun r => Bool.xor (f r) (g r)

def delta [DecidableEq R] (r : R) : Bits R := fun s => decide (s = r)

def colVec [DecidableEq R] : Column R → Bits R
  | .unused => zeroVec
  | .single r => delta r
  | .shared r s => addVec (delta r) (delta s)

inductive ColumnSpan [DecidableEq R] (columns : C → Column R) : Bits R → Prop where
  | zero : ColumnSpan columns zeroVec
  | col (c : C) : ColumnSpan columns (colVec (columns c))
  | add {f g : Bits R} : ColumnSpan columns f → ColumnSpan columns g →
      ColumnSpan columns (addVec f g)

private theorem xor_swap (a b : Bool) : Bool.xor a b = Bool.xor b a := by
  cases a <;> cases b <;> rfl

private theorem xor_through (a b c : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor b c) = Bool.xor a c := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem addVec_self (f : Bits R) : addVec f f = zeroVec := by
  funext r
  cases h : f r <;> simp [addVec, zeroVec, h]

private theorem addVec_swap (f g : Bits R) : addVec f g = addVec g f := by
  funext r
  exact xor_swap _ _

private theorem addVec_through (f g h : Bits R) :
    addVec (addVec f g) (addVec g h) = addVec f h := by
  funext r
  exact xor_through _ _ _

theorem edge_pair_in_span [DecidableEq R] {columns : C → Column R} {r s : R}
    (h : Adjacent columns r s) : ColumnSpan columns (addVec (delta r) (delta s)) := by
  obtain ⟨c, hc | hc⟩ := h
  · have ht := ColumnSpan.col (columns := columns) c
    rw [hc] at ht
    exact ht
  · rw [addVec_swap]
    have ht := ColumnSpan.col (columns := columns) c
    rw [hc] at ht
    exact ht

theorem component_pair_in_span [DecidableEq R] {columns : C → Column R} {r s : R}
    (h : Connected columns r s) : ColumnSpan columns (addVec (delta r) (delta s)) := by
  induction h with
  | refl => rw [addVec_self]; exact .zero
  | step he hp ih =>
    have ht := ColumnSpan.add (edge_pair_in_span he) ih
    rw [addVec_through] at ht
    exact ht

private theorem addVec_cancel_left (f g : Bits R) :
    addVec (addVec f g) g = f := by
  funext r
  simp only [addVec]
  generalize f r = a
  generalize g r = b
  cases a <;> cases b <;> rfl

theorem anchored_singleton_in_span [DecidableEq R] {columns : C → Column R} {r : R}
    (h : InAnchoredComponent columns r) : ColumnSpan columns (delta r) := by
  obtain ⟨a, ⟨c, hc⟩, hp⟩ := h
  have ht := ColumnSpan.col (columns := columns) c
  rw [hc] at ht
  have hsum := ColumnSpan.add (component_pair_in_span hp) ht
  change ColumnSpan columns (addVec (addVec (delta r) (delta a)) (delta a)) at hsum
  rwa [addVec_cancel_left] at hsum

/-- The only generators needed are free component pairs and anchored singletons. -/
inductive ComponentSpan [DecidableEq R] (columns : C → Column R) : Bits R → Prop where
  | zero : ComponentSpan columns zeroVec
  | pair {r s : R} : Connected columns r s →
      ComponentSpan columns (addVec (delta r) (delta s))
  | singleton {r : R} : InAnchoredComponent columns r → ComponentSpan columns (delta r)
  | add {f g : Bits R} : ComponentSpan columns f → ComponentSpan columns g →
      ComponentSpan columns (addVec f g)

theorem columnSpan_iff_componentSpan [DecidableEq R] (columns : C → Column R)
    (b : Bits R) : ColumnSpan columns b ↔ ComponentSpan columns b := by
  constructor
  · intro h
    induction h with
    | zero => exact .zero
    | col c =>
      cases hc : columns c with
      | unused => exact .zero
      | single r => exact .singleton ⟨r, ⟨c, hc⟩, .refl r⟩
      | shared r s => exact .pair (.step ⟨c, Or.inl hc⟩ (.refl s))
    | add _ _ ih jh => exact .add ih jh
  · intro h
    induction h with
    | zero => exact .zero
    | pair h => exact component_pair_in_span h
    | singleton h => exact anchored_singleton_in_span h
    | add _ _ ih jh => exact .add ih jh

#print axioms edge_pair_in_span
#print axioms component_pair_in_span
#print axioms anchored_singleton_in_span
#print axioms columnSpan_iff_componentSpan


def sumVec (marks : Bits R) (v : R → Bits R) : List R → Bits R
  | [] => zeroVec
  | r :: rs => addVec (fun q => marks r && v r q) (sumVec marks v rs)

private theorem xor_shuffle (a b c d : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor c d) =
    Bool.xor (Bool.xor a c) (Bool.xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem sumVec_zero (v : R → Bits R) (rows : List R) :
    sumVec zeroVec v rows = zeroVec := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [sumVec, ih]
    rfl

theorem sumVec_mark_linear (f g : Bits R) (v : R → Bits R) (rows : List R) :
    sumVec (addVec f g) v rows = addVec (sumVec f v rows) (sumVec g v rows) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [sumVec, sumVec, sumVec, ih]
    funext q
    simp only [addVec]
    generalize f r = a
    generalize g r = b
    cases h : v r q
    · simp only [Bool.and_false, Bool.false_xor]
    · simpa only [Bool.and_true] using xor_shuffle a b (sumVec f v rs q) (sumVec g v rs q)

theorem sumVec_value_linear (f : Bits R) (v w : R → Bits R) (rows : List R) :
    sumVec f (fun r => addVec (v r) (w r)) rows =
      addVec (sumVec f v rows) (sumVec f w rows) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [sumVec, sumVec, sumVec, ih]
    funext q
    simp only [addVec]
    cases h : f r
    · simp only [Bool.false_and, Bool.false_xor]
    · simpa only [Bool.true_and] using xor_shuffle (v r q) (w r q) (sumVec f v rs q) (sumVec f w rs q)

theorem sumVec_single_mark [DecidableEq R] (r : R) (v : R → Bits R)
    (rows : List R) (hn : rows.Nodup) :
    sumVec (delta r) v rows = (if r ∈ rows then v r else zeroVec) := by
  induction rows with
  | nil => simp [sumVec]
  | cons s ss ih =>
    have ⟨hno, hnodup⟩ := List.nodup_cons.mp hn
    rw [sumVec, ih hnodup]
    by_cases h : s = r
    · subst s
      simp [hno, delta]
      funext q
      simp [addVec, zeroVec]
    · by_cases hmem : r ∈ ss
      · simp [h, Ne.symm h, hmem, delta]
        funext q
        simp [addVec]
      · simp [h, Ne.symm h, hmem, delta]
        funext q
        simp [addVec, zeroVec]

theorem sumVec_diagonal [DecidableEq R] (b : Bits R) (rows : List R)
    (hn : rows.Nodup) (r : R) :
    sumVec b delta rows r = (if r ∈ rows then b r else false) := by
  induction rows with
  | nil => simp [sumVec, zeroVec]
  | cons s ss ih =>
    have ⟨hno, hnodup⟩ := List.nodup_cons.mp hn
    simp only [sumVec, addVec, ih hnodup]
    by_cases h : r = s
    · subst s
      simp [hno, delta]
    · by_cases hmem : r ∈ ss
      · simp [h, hmem, delta]
      · simp [h, hmem, delta]

theorem sumVec_in_span [DecidableEq R] (columns : C → Column R) (b : Bits R)
    (v : R → Bits R) (rows : List R)
    (h : ∀ r, b r = true → ColumnSpan columns (v r)) :
    ColumnSpan columns (sumVec b v rows) := by
  induction rows with
  | nil => exact .zero
  | cons r rs ih =>
    unfold sumVec
    apply ColumnSpan.add _ ih
    cases hr : b r
    · exact .zero
    · exact h r hr


private theorem row_in_component (columns : C → Column R) (q : Component columns) :
    ∃ r, component columns r = q := by
  induction q using Quotient.ind with
  | _ r => exact ⟨r, rfl⟩

/-- An arbitrary but fixed representative for every connected component. -/
private noncomputable def chooseRep (columns : C → Column R) (q : Component columns) : R :=
  Classical.choose (row_in_component columns q)

noncomputable def representative (columns : C → Column R) (r : R) : R :=
  chooseRep columns (component columns r)

theorem representative_connected (columns : C → Column R) (r : R) :
    Connected columns (representative columns r) r :=
  Quotient.exact (Classical.choose_spec (row_in_component columns (component columns r)))

theorem representative_eq {columns : C → Column R} {r s : R}
    (h : Connected columns r s) : representative columns r = representative columns s := by
  exact congrArg (chooseRep columns) (Quotient.sound h)

/-- Push an RHS bit at a row to its component representative by XOR. -/
noncomputable def componentParity [DecidableEq R] (columns : C → Column R)
    (rows : List R) (b : Bits R) : Bits R :=
  sumVec b (fun r => delta (representative columns r)) rows

theorem componentParity_add [DecidableEq R] (columns : C → Column R)
    (rows : List R) (f g : Bits R) :
    componentParity columns rows (addVec f g) =
      addVec (componentParity columns rows f) (componentParity columns rows g) :=
  sumVec_mark_linear f g _ rows

theorem componentParity_delta [DecidableEq R] (columns : C → Column R)
    (rows : List R) (hn : rows.Nodup) (all : ∀ r, r ∈ rows) (r : R) :
    componentParity columns rows (delta r) = delta (representative columns r) := by
  unfold componentParity
  rw [sumVec_single_mark _ _ _ hn, ite_eq_left (all r)]

theorem componentParity_eq_zero_for_span [DecidableEq R]
    (columns : C → Column R) (rows : List R) (hn : rows.Nodup)
    (all : ∀ r, r ∈ rows) {b : Bits R} (hb : ColumnSpan columns b)
    (r : R) (hr : ¬ InAnchoredComponent columns r) :
    componentParity columns rows b r = false := by
  have hc := (columnSpan_iff_componentSpan columns b).mp hb
  clear hb
  induction hc with
  | zero =>
    unfold componentParity
    rw [sumVec_zero]
    rfl
  | pair hp =>
    rw [componentParity_add, componentParity_delta columns rows hn all,
      componentParity_delta columns rows hn all, representative_eq hp, addVec_self]
    rfl
  | @singleton s hs =>
    rw [componentParity_delta columns rows hn all]
    have ne : r ≠ representative columns s := by
      intro he
      subst r
      obtain ⟨a, ha, hsa⟩ := hs
      exact hr ⟨a, ha, connected_trans (representative_connected columns s) hsa⟩
    simp [delta, ne]
  | add _ _ ih jh =>
    rw [componentParity_add]
    simp [addVec, ih, jh]

/-- Exact finite affine consistency for any enumerated row set:
an RHS is generated by the at-most-two-occurrence columns iff its XOR
in every component with no single-occurrence column is zero. -/
theorem affine_consistency_iff [DecidableEq R]
    (columns : C → Column R) (rows : List R)
    (hn : rows.Nodup) (all : ∀ r, r ∈ rows) (b : Bits R) :
    ColumnSpan columns b ↔
      ∀ r, ¬ InAnchoredComponent columns r → componentParity columns rows b r = false := by
  constructor
  · exact fun h r hr => componentParity_eq_zero_for_span columns rows hn all h r hr
  · intro h
    have diagonal (g : Bits R) : sumVec g delta rows = g := by
      funext r
      rw [sumVec_diagonal g rows hn r, ite_eq_left (all r)]
    have hcollapsed : ColumnSpan columns (componentParity columns rows b) := by
      rw [← diagonal (componentParity columns rows b)]
      apply sumVec_in_span
      intro r hr
      apply anchored_singleton_in_span
      classical
      by_cases ha : InAnchoredComponent columns r
      · exact ha
      · rw [h r ha] at hr
        contradiction
    have hmoves : ColumnSpan columns (addVec b (componentParity columns rows b)) := by
      have hsum : ColumnSpan columns
          (sumVec b (fun r => addVec (delta r) (delta (representative columns r))) rows) := by
        apply sumVec_in_span
        intro r _
        exact component_pair_in_span (connected_symm (representative_connected columns r))
      rw [sumVec_value_linear, diagonal] at hsum
      exact hsum
    have hsum := ColumnSpan.add hmoves hcollapsed
    rwa [addVec_cancel_left] at hsum

#print axioms representative_connected
#print axioms representative_eq
#print axioms componentParity_eq_zero_for_span
#print axioms affine_consistency_iff


theorem representative_eq_iff (columns : C → Column R) (r s : R) :
    representative columns r = representative columns s ↔ Connected columns r s := by
  constructor
  · intro h
    have a := representative_connected columns r
    have b := representative_connected columns s
    rw [h] at a
    exact connected_trans (connected_symm a) b
  · exact representative_eq

/-- XOR of the RHS entries in the component of r, evaluated on a concrete row list. -/
noncomputable def literalComponentXor (columns : C → Column R) (rows : List R)
    (b : Bits R) (r : R) : Bool := by
  classical
  exact ((rows.map (fun s => b s && decide (Connected columns s r))).foldr Bool.xor false)

theorem projected_eq_literal [DecidableEq R] (columns : C → Column R) (rows : List R)
    (b : Bits R) (r : R) :
    componentParity columns rows b (representative columns r) =
      literalComponentXor columns rows b r := by
  classical
  induction rows with
  | nil => rfl
  | cons s ss ih =>
    have e : delta (representative columns s) (representative columns r) =
        decide (Connected columns s r) := by
      by_cases h : Connected columns s r
      · have eq := (representative_eq h).symm
        simp [delta, h, eq]
      · have ne : representative columns r ≠ representative columns s := by
          intro eq
          exact h ((representative_eq_iff columns s r).mp eq.symm)
        simp [delta, h, ne]
    unfold componentParity literalComponentXor at ih
    simp only [componentParity, literalComponentXor, sumVec, addVec, List.map_cons,
      List.foldr_cons, e, ih]

theorem projected_eq_zero_off_rep [DecidableEq R] (columns : C → Column R)
    (rows : List R) (b : Bits R) (r : R) (hr : representative columns r ≠ r) :
    componentParity columns rows b r = false := by
  induction rows with
  | nil => rfl
  | cons s ss ih =>
    have ne : r ≠ representative columns s := by
      intro he
      subst r
      exact hr (representative_eq (representative_connected columns s))
    unfold componentParity at ih
    simp only [componentParity, sumVec, addVec, delta, ne, decide_false, Bool.and_false,
      Bool.false_xor, ih]

theorem affine_consistency_iff_literal [DecidableEq R]
    (columns : C → Column R) (rows : List R)
    (hn : rows.Nodup) (all : ∀ r, r ∈ rows) (b : Bits R) :
    ColumnSpan columns b ↔
      ∀ r, ¬ InAnchoredComponent columns r → literalComponentXor columns rows b r = false := by
  rw [affine_consistency_iff columns rows hn all b]
  constructor
  · intro h r hr
    rw [← projected_eq_literal columns rows b r]
    apply h
    rintro ⟨s, hs, hp⟩
    exact hr ⟨s, hs, connected_trans (connected_symm (representative_connected columns r)) hp⟩
  · intro h r hr
    by_cases he : representative columns r = r
    · rw [← he, projected_eq_literal columns rows b r]
      exact h r hr
    · exact projected_eq_zero_off_rep columns rows b r he

def sumColumns [DecidableEq R] (columns : C → Column R) (used : List C) : Bits R :=
  (used.map (fun c => colVec (columns c))).foldr addVec zeroVec

private theorem sumColumns_append [DecidableEq R] (columns : C → Column R)
    (as bs : List C) :
    sumColumns columns (as ++ bs) = addVec (sumColumns columns as) (sumColumns columns bs) := by
  have assoc (a b c : Bits R) :
      addVec a (addVec b c) = addVec (addVec a b) c := by
    funext r
    simp only [addVec]
    generalize a r = x
    generalize b r = y
    generalize c r = z
    cases x <;> cases y <;> cases z <;> rfl
  induction as with
  | nil =>
    funext r
    simp [sumColumns, addVec, zeroVec]
  | cons c cs ih =>
    simpa only [sumColumns, List.cons_append, List.map_cons, List.foldr_cons] using
      calc
        addVec (colVec (columns c)) (sumColumns columns (cs ++ bs)) =
            addVec (colVec (columns c)) (addVec (sumColumns columns cs) (sumColumns columns bs)) := by rw [ih]
        _ = addVec (addVec (colVec (columns c)) (sumColumns columns cs)) (sumColumns columns bs) := assoc _ _ _

theorem columnSpan_iff_sumColumns [DecidableEq R] (columns : C → Column R) (b : Bits R) :
    ColumnSpan columns b ↔ ∃ used : List C, sumColumns columns used = b := by
  constructor
  · intro hb
    induction hb with
    | zero => exact ⟨[], rfl⟩
    | col c =>
      refine ⟨[c], ?_⟩
      funext r
      simp [sumColumns, addVec, zeroVec]
    | add _ _ ih jh =>
      obtain ⟨as, ha⟩ := ih
      obtain ⟨bs, hb⟩ := jh
      refine ⟨as ++ bs, ?_⟩
      rw [sumColumns_append, ha, hb]
  · rintro ⟨used, rfl⟩
    induction used with
    | nil => exact .zero
    | cons c cs ih => exact .add (.col c) ih


/-- Existence of a finite list of column indices whose XOR is the RHS. Repeated
indices are harmless in characteristic two and cancel pairwise. -/
theorem exists_column_sum_iff_componentXor [DecidableEq R]
    (columns : C → Column R) (rows : List R)
    (hn : rows.Nodup) (all : ∀ r, r ∈ rows) (b : Bits R) :
    (∃ used : List C, sumColumns columns used = b) ↔
      ∀ r, ¬ InAnchoredComponent columns r → literalComponentXor columns rows b r = false :=
  (columnSpan_iff_sumColumns columns b).symm.trans
    (affine_consistency_iff_literal columns rows hn all b)

#print axioms exists_column_sum_iff_componentXor
#print axioms affine_consistency_iff_literal
#print axioms columnSpan_iff_sumColumns

end CycleIncidence
