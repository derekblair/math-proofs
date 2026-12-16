import MathProofs.C6Sharp.Stocks

/-! Weighted degree bounds, including a single charge for a mask that cannot repeat. -/

open Finset

namespace C6WeightedIncidence

open Finset
open scoped BigOperators

theorem singleton_charge {U F : Type*} [Fintype U] [Fintype F]
    (ty : U → F) (charge : F → ℕ)
    (unique : ∀ u v, ty u = ty v → charge (ty u) ≠ 0 → u = v) :
    (∑ u, charge (ty u)) ≤ ∑ f, charge f := by
  classical
  let P := (univ : Finset U).filter fun u => charge (ty u) ≠ 0
  have hs : (∑ u ∈ P, charge (ty u)) = ∑ u, charge (ty u) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases h : charge (ty u) = 0 <;> simp [h]
  have he : (∑ f ∈ P.image ty, charge f) = ∑ u ∈ P, charge (ty u) := by
    apply sum_image
    intro u hu v hv eq
    exact unique u v eq (mem_filter.mp hu).2
  calc
    _ = ∑ f ∈ P.image ty, charge f := hs.symm.trans he.symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem weighted_incidence_with_charge {I U F : Type*} [Fintype I] [Fintype U] [Fintype F]
    (A T : I → U → Prop) [DecidableRel A] [DecidableRel T]
    (w d : I → ℕ) (Δ : ℕ) (ty : U → F) (charge : F → ℕ)
    (unique : ∀ u v, ty u = ty v → charge (ty u) ≠ 0 → u = v)
    (column : ∀ u, (univ.filter fun i => T i u).card ≤
      (∑ i, if A i u then w i else 0) + charge (ty u))
    (row : ∀ i, (univ.filter fun u => A i u).card ≤ Δ - d i) :
    (∑ i, (univ.filter fun u => T i u).card) ≤
      (∑ i, w i * (Δ - d i)) + ∑ f, charge f := by
  classical
  have flip : (∑ i, (univ.filter fun u => T i u).card) =
      ∑ u, (univ.filter fun i => T i u).card := by
    simp only [card_filter]
    exact sum_comm
  have rows : (∑ u, ∑ i, if A i u then w i else 0) ≤ ∑ i, w i * (Δ - d i) := by
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    have h : (∑ u, if A i u then w i else 0) =
        (univ.filter fun u => A i u).card * w i := by
      rw [← sum_filter]
      simp
    rw [h, mul_comm _ (w i)]
    exact Nat.mul_le_mul_left _ (row i)
  rw [flip]
  refine (sum_le_sum fun u _ => column u).trans ?_
  rw [sum_add_distrib]
  exact Nat.add_le_add rows (singleton_charge ty charge unique)

end C6WeightedIncidence

namespace C6ActualIncidence

open Finset
open scoped BigOperators

theorem edge_bound_with_charge {I V F : Type*} [Fintype I] [Fintype V] [Fintype F]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c : I ↪ V) [Fintype (Exterior c)] (w : I → ℕ) {Δ core goal : ℕ}
    (ty : Exterior c → F) (charge : F → ℕ)
    (unique : ∀ u v, ty u = ty v → charge (ty u) ≠ 0 → u = v)
    (cap : ∀ i, G.degree (c i) ≤ Δ)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (interior : (interiorEdges H c).card ≤ core)
    (column : ∀ u : Exterior c, (univ.filter fun i => H.Adj (c i) u.val).card ≤
      (∑ i, if G.Adj (c i) u.val then w i else 0) + charge (ty u))
    (arithmetic : core + (∑ i, w i *
      (Δ - (univ.filter fun j : I => G.Adj (c i) (c j)).card)) +
        (∑ f, charge f) ≤ goal) : H.edgeFinset.card ≤ goal := by
  have hw := C6WeightedIncidence.weighted_incidence_with_charge
    (fun i (u : Exterior c) => G.Adj (c i) u.val)
    (fun i (u : Exterior c) => H.Adj (c i) u.val)
    w (fun i => (univ.filter fun j : I => G.Adj (c i) (c j)).card)
    Δ ty charge unique column (fun i => row_bound G c i Δ (cap i))
  have ht := total_le H c cover
  omega

end C6ActualIncidence

namespace C6Skeleton.ContactMask

open Finset
open Ports
open scoped BigOperators

variable {k : ℕ} {V : Type*} {G H : SimpleGraph V}

theorem bound_from_contact_dual [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin k, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (Δ bound : Nat) (cap : ∀ v, G.degree v ≤ Δ)
    (bank : List (Finset (Fin (2*k))))
    (actual : ∀ x, (∀ i, x ≠ c i) → (contacts H c x).Nonempty → contacts G c x ∈ bank)
    (w : Fin (2*k) → Nat)
    (columns : ∀ s ∈ bank, (potential g s).card ≤ ∑ i, if i ∈ s then w i else 0)
    (arith : (insideCand (k := k) g).card + (∑ i, w i * (Δ - rowCount g i)) ≤ bound) :
    H.edgeFinset.card ≤ bound := by
  classical
  let : Fintype (C6ActualIncidence.Exterior c) := Fintype.ofFinite _
  have int := interior_le_insideCand c amb hpair strong sub
  refine C6ActualIncidence.edge_bound_with_charge G H c w
    (Δ := Δ) (core := (insideCand (k := k) g).card) (goal := bound)
    (fun _ => ()) (fun _ => 0) (fun _ _ _ h => (h rfl).elim)
    (fun i => cap (c i)) cover int ?_ ?_
  · intro u
    let x := u.val
    have off (i : Fin (2*k)) : x ≠ c i := fun e => u.property ⟨i,e.symm⟩
    change (contacts H c x).card ≤ (∑ i, if G.Adj (c i) x then w i else 0) + 0
    rw [Nat.add_zero]
    by_cases use : (contacts H c x).Nonempty
    · have le := card_le_card (actual_subset_potential g c x off amb hpair sub strong)
      have col := columns _ (actual x off use)
      exact le.trans (by simpa only [mem_contacts] using col)
    · have h : contacts H c x = ∅ := not_nonempty_iff_eq_empty.mp use
      simp [h]
  · simpa only [rowCount_chart c amb, Finset.sum_const_zero, Nat.add_zero] using arith

end C6Skeleton.ContactMask

namespace C6Skeleton.ContactMask

open Finset
open Ports
open scoped BigOperators
variable {k : ℕ} {V : Type*} {G H : SimpleGraph V}

/-- A finite weight certificate with a possible deficit at only one exterior
vertex. Unlike per-type stock, this counts a single deficit over all types. -/
theorem bound_from_one_exception [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin k, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (Δ bound slack : Nat) (cap : ∀ v, G.degree v ≤ Δ)
    (bank flagged : List (Finset (Fin (2*k))))
    (actual : ∀ x, (∀ i, x ≠ c i) → (contacts H c x).Nonempty → contacts G c x ∈ bank)
    (atMostOne : ∀ x y, (∀ i, x ≠ c i) → (∀ i, y ≠ c i) →
      contacts G c x ∈ flagged → contacts G c y ∈ flagged → x = y)
    (w : Fin (2*k) → Nat)
    (columns : ∀ s ∈ bank, (potential g s).card ≤
      (∑ i, if i ∈ s then w i else 0) + (if s ∈ flagged then slack else 0))
    (arith : (insideCand (k := k) g).card + (∑ i, w i * (Δ - rowCount g i)) + slack ≤ bound) :
    H.edgeFinset.card ≤ bound := by
  classical
  let : Fintype (C6ActualIncidence.Exterior c) := Fintype.ofFinite _
  let ty (u : C6ActualIncidence.Exterior c) : Bool := decide (contacts G c u.val ∈ flagged)
  let charge (b : Bool) : Nat := if b then slack else 0
  have off (u : C6ActualIncidence.Exterior c) (i : Fin (2*k)) : u.val ≠ c i :=
    fun e => u.property ⟨i,e.symm⟩
  have int := interior_le_insideCand c amb hpair strong sub
  refine C6ActualIncidence.edge_bound_with_charge G H c w
    (Δ := Δ) (core := (insideCand (k := k) g).card) (goal := bound)
    ty charge ?_ (fun i => cap (c i)) cover int ?_ ?_
  · intro u v same nonzero
    have t : ty u = true := by
      cases e : ty u
      · simp [charge,e] at nonzero
      · rfl
    refine Subtype.ext (atMostOne u.val v.val (off u) (off v) ?_ ?_)
    · exact of_decide_eq_true t
    · exact of_decide_eq_true (same.symm.trans t)
  · intro u
    change (contacts H c u.val).card ≤
      (∑ i, if G.Adj (c i) u.val then w i else 0) + charge (ty u)
    by_cases used : (contacts H c u.val).Nonempty
    · have le := card_le_card (actual_subset_potential g c u.val (off u) amb hpair sub strong)
      have col := columns _ (actual u.val (off u) used)
      exact le.trans (by simpa [ty,charge,mem_contacts] using col)
    · have h : contacts H c u.val = ∅ := not_nonempty_iff_eq_empty.mp used
      simp [h]
  · rw [Fintype.sum_bool]
    simpa only [rowCount_chart c amb, charge, Bool.false_eq_true, ite_false, ite_true,
      Bool.true_eq, Nat.zero_add, Nat.add_zero] using arith

end C6Skeleton.ContactMask

namespace C6Skeleton.ContactMask
open Finset

/-- A contact type is active only if a real outsider sees an edge of H. -/
def ActiveType {k : ℕ} {V : Type*} (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (c : Fin (2*k) ↪ V)
    (s : Finset (Fin (2*k))) : Prop :=
  ∃ x, (∀ i, x ≠ c i) ∧ (contacts H c x).Nonempty ∧ contacts G c x = s

/-- Splitting on a used contact type discards every type with a certified
eight-cycle obstruction against it. This does not constrain its own
multiplicity. -/
theorem split_active_types {k : ℕ} {V : Type*} {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    {g : Graph} {c : Fin (2*k) ↪ V} (len : g.length = 2*k)
    (high : ∀ i : Fin (2*k), adj g i.val (2*k) = false ∧ adj g i.val (2*k+1) = false)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6)
    (bank : List (Finset (Fin (2*k)))) (pivot : Finset (Fin (2*k)))
    (ban : List (Finset (Fin (2*k))))
    (covered : ∀ s, ActiveType G H c s → s ∈ bank)
    (witness : ∀ t ∈ ban, t ≠ pivot ∧ ∃ w : Nat,
      cycleWitness (twoOutsideGraph g (maskList pivot) (maskList t) false) w = true) :
    (∀ s, ActiveType G H c s → s ∈ bank.filter (fun t => decide (t ≠ pivot))) ∨
    (∀ s, ActiveType G H c s → s ∈ bank.filter (fun t => decide (t ∉ ban))) := by
  by_cases P : ActiveType G H c pivot
  · right
    intro s S
    apply List.mem_filter.mpr
    refine ⟨covered s S, decide_eq_true ?_⟩
    intro hb
    obtain ⟨hne,w,hw⟩ := witness s hb
    obtain ⟨x,ox,_,eqx⟩ := P
    obtain ⟨y,oy,_,eqy⟩ := S
    have eq := pair_contact_cut len high c ox oy amb free pivot s eqx eqy w hw
    subst y
    exact hne (eqy.symm.trans eqx)
  · left
    intro s S
    exact List.mem_filter.mpr ⟨covered s S,
      decide_eq_true (fun e => P (e ▸ S))⟩

end C6Skeleton.ContactMask

namespace C6Skeleton.ContactMask

open Finset Ports
open scoped BigOperators

/-- The finite list provides a concrete cycle witness for every ban entry,
including its exact orientation. -/
theorem split_active_from_codes {k : ℕ} {V : Type*} {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    {g : Graph} {c : Fin (2*k) ↪ V} (len : g.length = 2*k)
    (high : ∀ i : Fin (2*k), adj g i.val (2*k) = false ∧ adj g i.val (2*k+1) = false)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6)
    (bank : List (Finset (Fin (2*k)))) (pivot : Finset (Fin (2*k)))
    (bans : List (Finset (Fin (2*k)) × Nat))
    (covered : ∀ s, ActiveType G H c s → s ∈ bank)
    (checked : bans.all (fun t => decide (t.1 ≠ pivot) &&
      cycleWitness (twoOutsideGraph g (maskList pivot) (maskList t.1) false) t.2) = true) :
    (∀ s, ActiveType G H c s → s ∈ bank.filter (fun t => decide (t ≠ pivot))) ∨
    (∀ s, ActiveType G H c s → s ∈ bank.filter (fun t => decide (t ∉ bans.map Prod.fst))) := by
  apply split_active_types len high amb free bank pivot (bans.map Prod.fst) covered
  intro t ht
  obtain ⟨⟨s,w⟩,hs,rfl⟩ := List.mem_map.mp ht
  have chk := List.all_eq_true.mp checked _ hs
  simp only [Bool.and_eq_true] at chk
  exact ⟨of_decide_eq_true chk.1,w,chk.2⟩

theorem bank_of_paths {k : ℕ} {V : Type*} {G H : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V) (len : g.length = 2*k)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (zero : OutsideZero (k := k) g)
    (hpair : ∀ i : Fin k, H.Adj (c (pairEnd i false)) (c (pairEnd i true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 6)
    (Δ : ℕ) (cap : ∀ v, G.degree v ≤ Δ)
    (paths : List (ContactPath k)) (bank : List (Finset (Fin (2*k))))
    (checked : paths.all (fun p => cycleWitness (oneOutsideGraph g p.left p.right) p.cycle) = true)
    (complete : ∀ s ∈ pairedMaskBank g Δ paths, s ∈ bank) :
    ∀ s, ActiveType G H c s → s ∈ bank := by
  intro s act
  obtain ⟨x,off',used,rfl⟩ := act
  exact complete _ (actual_mask_in_bank g c x off' len amb zero hpair sub strong free
    Δ cap paths (fun p hp => List.all_eq_true.mp checked p hp)
    _ (pairedMaskBank_complete g Δ paths) used)

end C6Skeleton.ContactMask
