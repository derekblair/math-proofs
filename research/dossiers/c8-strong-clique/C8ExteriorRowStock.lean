import C8CapContactTypes
import C8PairContactCut

namespace C8Skeleton.ContactMask

open Finset
open Ports
open scoped BigOperators
variable {k : ℕ} {V : Type*} {G H : SimpleGraph V}

def spokeCount [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : Fin (2*k) ↪ V) [Fintype (C8ActualIncidence.Exterior c)] (i : Fin (2*k)) : Nat :=
  (univ.filter fun u : C8ActualIncidence.Exterior c => H.Adj (c i) u.val).card

theorem spokeCount_le_budget [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V) [Fintype (C8ActualIncidence.Exterior c)]
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (sub : H ≤ G) (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (i : Fin (2*k)) :
    spokeCount H c i ≤ Δ - rowCount g i := by
  unfold spokeCount
  have le : (univ.filter fun u : C8ActualIncidence.Exterior c => H.Adj (c i) u.val) ⊆
      (univ.filter fun u : C8ActualIncidence.Exterior c => G.Adj (c i) u.val) := by
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _, sub (mem_filter.mp hu).2⟩
  apply (card_le_card le).trans
  simpa only [rowCount_chart c amb] using (C8ActualIncidence.row_bound G c i Δ (cap (c i)))

theorem spokeCount_empty [Fintype V] [DecidableRel H.Adj]
    (c : Fin (2*k) ↪ V) [Fintype (C8ActualIncidence.Exterior c)] (i : Fin (2*k))
    (none : ∀ x, (∀ j, x ≠ c j) → ¬ H.Adj (c i) x) :
    spokeCount H c i = 0 := by
  unfold spokeCount
  rw [card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro u hu
  exact none u.val (fun j e => u.property ⟨j,e.symm⟩) (mem_filter.mp hu).2

theorem bound_from_stocks [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V) [Fintype (C8ActualIncidence.Exterior c)]
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin k, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (stock : Fin (2*k) → Nat) (bound : Nat)
    (le : ∀ i, spokeCount H c i ≤ stock i)
    (arith : (insideCand (k := k) g).card + (∑ i, stock i) ≤ bound) :
    H.edgeFinset.card ≤ bound := by
  have int := interior_le_insideCand c amb hpair strong sub
  have count := C8ActualIncidence.total_le H c cover
  have stocks : (∑ i, spokeCount H c i) ≤ ∑ i, stock i :=
    sum_le_sum fun i _ => le i
  change H.edgeFinset.card ≤ (C8ActualIncidence.interiorEdges H c).card +
    (∑ i, spokeCount H c i) at count
  omega

def restrictedStock (g : Graph) (Δ : Nat) (allowed : Finset (Fin (2*k)))
    (i : Fin (2*k)) : Nat := if i ∈ allowed then Δ - rowCount g i else 0

theorem bound_from_allowed_roots [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (g : Graph) (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (hpair : ∀ j : Fin k, H.Adj (c (pairEnd j false)) (c (pairEnd j true)))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (Δ bound : Nat) (cap : ∀ v, G.degree v ≤ Δ)
    (allowed : Finset (Fin (2*k)))
    (used : ∀ i x, (∀ j, x ≠ c j) → H.Adj (c i) x → i ∈ allowed)
    (arith : (insideCand (k := k) g).card + (∑ i, restrictedStock g Δ allowed i) ≤ bound) :
    H.edgeFinset.card ≤ bound := by
  classical
  letI : Fintype (C8ActualIncidence.Exterior c) := Fintype.ofFinite _
  refine bound_from_stocks g c amb hpair sub strong cover (restrictedStock g Δ allowed) bound ?_ arith
  intro i
  by_cases yes : i ∈ allowed
  · simpa only [restrictedStock, if_pos yes] using spokeCount_le_budget g c amb sub Δ cap i
  · have zero := spokeCount_empty c i (fun x off edge => yes (used i x off edge))
    simp [restrictedStock, yes, zero]

theorem singleton_contact_cut {g : Graph} (len : g.length = 2*k)
    (high : ∀ i : Fin (2*k), adj g i.val (2*k) = false ∧ adj g i.val (2*k+1) = false)
    (c : Fin (2*k) ↪ V)
    (amb : ∀ i j : Fin (2*k), adj g i.val j.val = true ↔ G.Adj (c i) (c j))
    (sub : H ≤ G) (strong : StrongEdges G H)
    (free : ¬ ∃ z : V, ∃ p : G.Walk z z, p.IsCycle ∧ p.length = 8)
    (a b : Fin (2*k)) (ab : a ≠ b) (non : adj g a.val b.val = false)
    (nocrossA : ∀ x, (∀ i, x ≠ c i) → H.Adj (c a) x → ¬ G.Adj x (c b))
    (nocrossB : ∀ y, (∀ i, y ≠ c i) → H.Adj (c b) y → ¬ G.Adj (c a) y)
    (w : Nat) (test : cycleWitness (twoOutsideGraph g [a] [b] true) w = true) :
    (∀ x, (∀ i, x ≠ c i) → ¬ H.Adj (c a) x) ∨
    (∀ y, (∀ i, y ≠ c i) → ¬ H.Adj (c b) y) := by
  classical
  by_cases ex : ∃ x, (∀ i, x ≠ c i) ∧ H.Adj (c a) x
  · right
    obtain ⟨x, hx, ha⟩ := ex
    intro y hy hb
    have nx := nocrossA x hx ha
    have ny := nocrossB y hy hb
    have ne : x ≠ y := by intro e; exact nx (e ▸ (sub hb).symm)
    have no : ¬ G.Adj (c a) (c b) := by
      intro h
      have e := (amb a b).2 h
      rw [non] at e
      contradiction
    have cross := forced_cross ne c hx hy ab ha hb no nx ny strong
    have free' := two_outside_no_cycle len high c x y ne hx hy amb [a] [b]
      (by intro i hi; have e : i = a := List.mem_singleton.mp hi; subst i; exact (sub ha).symm)
      (by intro i hi; have e : i = b := List.mem_singleton.mp hi; subst i; exact (sub hb).symm)
      true (fun _ => cross) free w
    rw [test] at free'
    contradiction
  · left
    exact fun x hx ha => ex ⟨x,hx,ha⟩

#print axioms spokeCount_le_budget
#print axioms spokeCount_empty
#print axioms bound_from_stocks
#print axioms bound_from_allowed_roots
#print axioms singleton_contact_cut
end C8Skeleton.ContactMask
