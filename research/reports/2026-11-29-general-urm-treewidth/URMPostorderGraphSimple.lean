import URMPostorderGraphMachine

/-!
Simple graphs on the packet's natural names. Check the nice-tree
conditions on the actual numbered output, with unordered keys for
introduced edges. Either orientation recovers the entire input row.
The formalization here uses predicates on names and lists of keys.
Translation to the finite-set matching solver is a separate step.
-/
namespace URMBitRun.Graph.Simple

open URMSeparator
variable {p w t : Nat} {es : List (Row p w)}

def canonical (x y : Nat) := if x ≤ y then (x,y) else (y,x)

def key (e : Row p w) := canonical (names e).1 (names e).2

theorem canonical_eq (a b x y : Nat) :
    canonical a b = canonical x y ↔ (a,b) = (x,y) ∨ (a,b) = (y,x) := by
  unfold canonical
  split <;> split <;> simp only [Prod.mk.injEq] <;> omega

theorem key_iff (e : Row p w) (x y : Nat) :
    key e = canonical x y ↔ names e = (x,y) ∨ names e = (y,x) :=
  canonical_eq _ _ _ _

/-- The two flags and score play no role in simplicity. In particular
two records with opposite orientations cannot represent separate edges. -/
structure Promise (es : List (Row p w)) : Prop where
  loopless : ∀ e ∈ es, (names e).1 ≠ (names e).2
  unique : (es.map key).Nodup

def adjacent (es : List (Row p w)) (x y : Nat) :=
  Build.graph names es x y || Build.graph names es y x

theorem symmetric (es : List (Row p w)) (x y : Nat) :
    adjacent es x y = adjacent es y x := Bool.or_comm _ _

theorem adjacent_iff (es : List (Row p w)) (x y : Nat) :
    adjacent es x y = true ↔ canonical x y ∈ es.map key := by
  simp only [adjacent,Build.graph,Bool.or_eq_true,List.any_eq_true,
    decide_eq_true_eq,List.mem_map,key_iff]
  constructor
  · rintro (⟨e,m,h⟩|⟨e,m,h⟩)
    · exact ⟨e,m,.inl h⟩
    · exact ⟨e,m,.inr h⟩
  · rintro ⟨e,m,a|b⟩
    · exact .inl ⟨e,m,a⟩
    · exact .inr ⟨e,m,b⟩

theorem irreflexive (h : Promise es) (x : Nat) : adjacent es x x = false := by
  apply Bool.eq_false_iff.mpr
  intro edge
  obtain ⟨e,m,eq⟩ := List.mem_map.mp ((adjacent_iff es x x).mp edge)
  have same : names e = (x,x) := ((key_iff e x x).mp eq).elim id id
  exact h.loopless e m (by rw [same])

def lookup (es : List (Row p w)) (x y : Nat) :=
  es.find? fun e => decide (key e = canonical x y)

private theorem found {e : Row p w} {x y : Nat}
    (nd : (es.map key).Nodup) (m : e ∈ es) (eq : key e = canonical x y) :
    lookup es x y = some e := by
  unfold lookup
  induction es with
  | nil => simp at m
  | cons a es ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp m with rfl|m
    · exact List.find?_cons_of_pos (decide_eq_true eq)
    · have ne : key a ≠ canonical x y := fun h =>
        nd.1 (List.mem_map.mpr ⟨e,m,eq.trans h.symm⟩)
      rw [List.find?_cons_of_neg (by simp [ne])]
      exact ih nd.2 m

/-- The answer includes the orientation, both flags and the signed
word of the one matching record. -/
theorem lookup_iff (h : Promise es) (x y : Nat) (e : Row p w) :
    lookup es x y = some e ↔ e ∈ es ∧ (names e = (x,y) ∨ names e = (y,x)) := by
  rw [← key_iff]
  constructor
  · intro got
    unfold lookup at got
    have ok := List.find?_some got
    exact ⟨List.mem_of_find?_eq_some got,of_decide_eq_true ok⟩
  · exact fun a => found h.unique a.1 a.2

theorem lookup_both (h : Promise es) {e : Row p w} (m : e ∈ es) :
    lookup es (names e).1 (names e).2 = some e ∧
    lookup es (names e).2 (names e).1 = some e :=
  ⟨(lookup_iff h _ _ e).mpr ⟨m,.inl rfl⟩,(lookup_iff h _ _ e).mpr ⟨m,.inr rfl⟩⟩

abbrev Code (p w t : Nat) := Slots.Tree t (Row p w)

def bag : Code p w t → Slots.Region
  | .leaf => Slots.mem []
  | .add x _ d => fun y => y = x ∨ bag d y
  | .drop x _ d => fun y => bag d y ∧ y ≠ x
  | .edge _ _ _ d => bag d
  | .join l _ => bag l

def support : Code p w t → Slots.Region
  | .leaf => Slots.mem []
  | .add x _ d => fun y => y = x ∨ support d y
  | .drop _ _ d | .edge _ _ _ d => support d
  | .join l r => fun y => support l y ∨ support r y

def records : Code p w t → List (Row p w)
  | .leaf => []
  | .add _ _ d | .drop _ _ d => records d
  | .edge e _ _ d => records d ++ [e]
  | .join l r => records l ++ records r

variable {d : Code p w t} {r : Slots.Map t} {b v : Slots.Region} {rs : List (Row p w)}

theorem views (ok : Slots.Legal names d r b v rs) :
    bag d = b ∧ support d = v ∧ records d = rs ∧ ∀ x, b x → v x := by
  induction ok with
  | leaf => exact ⟨rfl,rfl,rfl,fun _ h => h⟩
  | add _ _ _ _ ih =>
    rw [bag,support,records,ih.1,ih.2.1,ih.2.2.1]
    exact ⟨rfl,rfl,rfl,fun x h => h.imp_right (ih.2.2.2 x)⟩
  | drop _ _ _ ih =>
    rw [bag,support,records,ih.1,ih.2.1,ih.2.2.1]
    exact ⟨rfl,rfl,rfl,fun x h => ih.2.2.2 x h.1⟩
  | edge _ _ _ _ ih =>
    rw [bag,support,records,ih.1,ih.2.1,ih.2.2.1]
    exact ⟨rfl,rfl,rfl,ih.2.2.2⟩
  | join _ _ _ il ir =>
    rw [bag,support,records,il.1,il.2.1,ir.2.1,il.2.2.1,ir.2.2.1]
    exact ⟨rfl,rfl,rfl,fun x h => .inl (il.2.2.2 x h)⟩
  | change _ _ ih => exact ih

/-- A cardinality bound expressed without an enumeration of the name universe. -/
def Fits (t : Nat) (b : Slots.Region) :=
  ∀ xs : List Nat, xs.Nodup → (∀ x ∈ xs, b x) → xs.length ≤ t+1

theorem fits (safe : Slots.Injects r b) : Fits t b := by
  intro xs nd sub
  have inj : (xs.map r).Nodup := by
    unfold List.Nodup
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (R := fun x y => x ≠ y)
      (fun a c ne eq => ne (safe _ (sub _ a) _ (sub _ c) eq)) nd
  have le := inj.length_le_of_subset (show xs.map r ⊆ List.finRange (t+1) from
    fun i _ => List.mem_finRange i)
  simpa only [List.length_map,List.length_finRange] using le

/-- Local conditions on the generated tree, independent of the
occurrence derivation. At a join the two supports meet exactly on
the shared bag, while the introduced key lists are disjoint. -/
def Valid (es : List (Row p w)) : Code p w t → Prop
  | .leaf => True
  | .add x _ d =>
    ¬support d x ∧ Fits t (fun y => y = x ∨ bag d y) ∧ Valid es d
  | .drop x _ d => bag d x ∧ Valid es d
  | .edge e i j d =>
    adjacent es (names e).1 (names e).2 = true ∧
    bag d (names e).1 ∧ bag d (names e).2 ∧ i ≠ j ∧
    key e ∉ (records d).map key ∧ lookup es (names e).1 (names e).2 = some e ∧
    Valid es d
  | .join l q =>
    bag l = bag q ∧ (∀ x, bag l x ↔ support l x ∧ support q x) ∧
    (∀ k ∈ (records l).map key, k ∉ (records q).map key) ∧ Valid es l ∧ Valid es q

theorem strengthen (h : Promise es) (ok : Slots.Legal names d r b v rs)
    (sub : rs ⊆ es) (nd : (rs.map key).Nodup) : Valid es d := by
  induction ok with
  | leaf => trivial
  | add _ fresh safe ok ih =>
    rw [Valid,(views ok).2.1,(views ok).1]
    exact ⟨fresh,fits safe,ih sub nd⟩
  | drop _ hit ok ih =>
    rw [Valid,(views ok).1]
    exact ⟨hit,ih sub nd⟩
  | edge e a c ok ih =>
    have m : e ∈ es := sub (List.mem_append_right _ List.mem_cons_self)
    rw [List.map_append,List.map_singleton,List.nodup_append] at nd
    rw [Valid,(views ok).1,(views ok).2.2.1]
    exact ⟨(adjacent_iff _ _ _).mpr (List.mem_map.mpr ⟨e,m,rfl⟩),a,c,
      fun eq => h.loopless e m (ok.injects _ a _ c eq),
      fun old => nd.2.2 _ old _ List.mem_cons_self rfl,(lookup_both h m).1,
      ih (fun _ hx => sub (List.mem_append_left _ hx)) nd.1⟩
  | join cross l q il iq =>
    have left := views l
    have right := views q
    rw [List.map_append,List.nodup_append] at nd
    rw [Valid,left.1,right.1,left.2.1,right.2.1,left.2.2.1,right.2.2.1]
    exact ⟨rfl,fun x => ⟨fun m => ⟨left.2.2.2 x m,right.2.2.2 x m⟩,
      fun m => cross x m.1 m.2⟩,fun k a c => nd.2.2 k a k c rfl,
      il (fun _ hx => sub (List.mem_append_left _ hx)) nd.1,
      iq (fun _ hx => sub (List.mem_append_right _ hx)) nd.2.1⟩
  | change _ _ ih => exact ih sub nd

/-- Coverage and validity for the same tree that the bit machine uses.
Input order is immaterial, but all payloads survive the permutation. -/
theorem root (h : Promise es) :
    Valid es (tree es) ∧ bag (tree es) = Slots.mem [] ∧
    (records (tree es)).Perm es ∧ ((records (tree es)).map key).Nodup ∧
    ∀ x y, adjacent es x y = true ↔ canonical x y ∈ (records (tree es)).map key := by
  obtain ⟨_,_,_,_,perm,_⟩ := Build.grouping names es
  have ok := Slots.number_ok names (Build.group names es).2.2
  have nd := (perm.map key).symm.nodup h.unique
  unfold tree
  rw [(views ok).1,(views ok).2.2.1]
  exact ⟨strengthen h ok (fun _ m => perm.mem_iff.mp m) nd,rfl,perm,nd,
    fun x y => (adjacent_iff es x y).trans (perm.map key).mem_iff.symm⟩

end URMBitRun.Graph.Simple

#print axioms URMBitRun.Graph.Simple.canonical_eq
#print axioms URMBitRun.Graph.Simple.key_iff
#print axioms URMBitRun.Graph.Simple.symmetric
#print axioms URMBitRun.Graph.Simple.adjacent_iff
#print axioms URMBitRun.Graph.Simple.irreflexive
#print axioms URMBitRun.Graph.Simple.lookup_iff
#print axioms URMBitRun.Graph.Simple.lookup_both
#print axioms URMBitRun.Graph.Simple.views
#print axioms URMBitRun.Graph.Simple.fits
#print axioms URMBitRun.Graph.Simple.strengthen
#print axioms URMBitRun.Graph.Simple.root
