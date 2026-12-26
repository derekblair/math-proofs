import URMActive

namespace URMPortEncoding.Machine
variable {V L : Type} [DecidableEq V] [DecidableEq L] [Fintype V]

abbrev Choice (V : Type) := Σ A : Finset V, A → A

def census (G : V → V → Prop) [DecidableRel G] (t : Term V L) : Finset (Choice V) :=
  Finset.univ.filter fun m =>
    m.2 ∈ acceptedOn m.1 G t (stream (extend m.1 m.2) t)

def URM (G : V → V → Prop) (m : Choice V) : Prop :=
  UniqueMate (fun x y : m.1 => G x y) m.2

variable (G : V → V → Prop) [DecidableRel G] (t : Term V L)
    (ok : t.Valid) (all : t.support = Set.univ) (graph : G = t.edge)
    (sym : ∀ ⦃x y⦄, G x y → G y x)

include ok all graph sym

theorem census_spec (m : Choice V) : m ∈ census G t ↔ URM G m := by
  have sub : (↑m.1 : Set V) ⊆ t.support := by rw [all]; exact Set.subset_univ _
  simp only [census,Finset.mem_filter,Finset.mem_univ,true_and,
    acceptedOn_spec G t ok sub graph sym,eq_self,and_true,URM]

theorem census_count (keep : Choice V → Bool) :
    ((census G t).filter fun m => keep m = true).card =
      Nat.card {m : Choice V // URM G m ∧ keep m = true} := by
  let s := (census G t).filter fun m => keep m = true
  have h : ∀ m, m ∈ s ↔ URM G m ∧ keep m = true := fun m => by
    rw [Finset.mem_filter,census_spec G t ok all graph sym]
  let e : ↥s ≃ {m : Choice V // URM G m ∧ keep m = true} :=
    ⟨fun m => ⟨m.val,(h _).mp m.property⟩,fun m => ⟨m.val,(h _).mpr m.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem census_opt (score : Choice V → ℕ) (k : ℕ) :
    (census G t).sup score ≤ k ↔ ∀ m, URM G m → score m ≤ k := by
  simp only [Finset.sup_le_iff,census_spec G t ok all graph sym]

theorem prefix_count (A : Finset V) (rs : List (Finset (L × L))) :
    ((census G t).filter fun m => m.1 = A ∧
      rs <+: stream (extend m.1 m.2) t).card =
      Nat.card {m : Choice V // URM G m ∧ m.1 = A ∧
        rs <+: stream (extend m.1 m.2) t} := by
  simpa only [decide_eq_true_eq] using census_count G t ok all graph sym
    (fun m => decide (m.1 = A ∧ rs <+: stream (extend m.1 m.2) t))

/-- Index the filtered census in any supplied total order. -/
noncomputable def indexing [LinearOrder (Choice V)] (ok : t.Valid) (all : t.support = Set.univ)
    (graph : G = t.edge) (sym : ∀ ⦃x y⦄, G x y → G y x) (keep : Choice V → Bool) :
    Fin ((census G t).filter fun m => keep m = true).card ≃
      {m : Choice V // URM G m ∧ keep m = true} := by
  let s := (census G t).filter fun m => keep m = true
  have h : ∀ m, m ∈ s ↔ URM G m ∧ keep m = true := fun m => by
    rw [Finset.mem_filter,census_spec G t ok all graph sym]
  exact (s.orderIsoOfFin rfl).toEquiv.trans
    ⟨fun m => ⟨m.val,(h _).mp m.property⟩,fun m => ⟨m.val,(h _).mpr m.property⟩,
      fun _ => rfl,fun _ => rfl⟩

theorem one_ticket [LinearOrder (Choice V)] (keep : Choice V → Bool)
    (m : {m : Choice V // URM G m ∧ keep m = true}) :
    ∃! i, indexing G t ok all graph sym keep i = m :=
  (indexing G t ok all graph sym keep).bijective.existsUnique m

end URMPortEncoding.Machine
